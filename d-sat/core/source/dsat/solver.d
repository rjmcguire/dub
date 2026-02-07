/**
 * SAT Solver Core - CDNL with VSIDS and Restarts
 *
 * Implements Conflict-Driven Clause Learning with:
 * - Two-watched literals for O(1) propagation
 * - VSIDS variable selection heuristic
 * - Phase saving
 * - Configurable restart strategies
 * - 1-UIP conflict analysis
 * - Non-chronological backjumping
 *
 * License: Boost Software License 1.0
 */
module dsat.solver;

import dsat.types;
import dsat.dimacs;
import dsat.implication;
import dsat.watched;
import dsat.vsids;
import dsat.restarts;

/**
 * The main SAT solver using CDNL with VSIDS and restarts.
 */
class Solver {
private:
    // Problem specification
    uint numVars_;
    Literal[][] clauses_;
    uint numOriginalClauses_;

    // Solver state
    ImplicationGraph graph_;
    WatchedLiterals watches_;
    VSIDS vsids_;
    PhaseSaving phases_;
    RestartPolicy restartPolicy_;
    SolverStats stats_;

    // Propagation queue
    size_t queueHead_;

    // Configuration
    ulong conflictLimit_ = ulong.max;
    ulong propagationLimit_ = ulong.max;

public:
    this() {
        numVars_ = 0;
        graph_.initialize(0);
        watches_.initialize(0);
        vsids_.initialize(0);
        phases_.initialize(0);
        restartPolicy_ = new LubyRestarts(100);  // Default: Luby with unit=100
    }

    // ========================================================================
    // Problem Construction API
    // ========================================================================

    Var newVar() {
        numVars_++;
        graph_.initialize(numVars_);
        watches_.initialize(numVars_);
        vsids_.initialize(numVars_);
        phases_.initialize(numVars_);
        return Var(numVars_);
    }

    Var[] newVars(uint count) {
        Var[] result;
        result.reserve(count);
        foreach (_; 0 .. count) {
            result ~= newVar();
        }
        return result;
    }

    bool addClause(Literal[] literals) {
        if (literals.length == 0) {
            return false;
        }

        foreach (lit; literals) {
            while (lit.var.id > numVars_) {
                newVar();
            }
            vsids_.bumpActivity(lit);
        }

        auto clauseIdx = cast(uint)clauses_.length;
        clauses_ ~= literals.dup;
        numOriginalClauses_ = cast(uint)clauses_.length;

        watches_.addClause(clauseIdx, clauses_[clauseIdx]);

        return true;
    }

    void loadDimacs(string content) {
        auto formula = parseDimacs(content);
        foreach (_; 0 .. formula.numVars) {
            newVar();
        }
        foreach (clause; formula.clauses) {
            addClause(clause);
        }
    }

    // ========================================================================
    // Configuration API
    // ========================================================================

    void setRestartPolicy(RestartPolicy policy) {
        restartPolicy_ = policy;
    }

    void setLubyRestarts(uint unitRun = 100) {
        restartPolicy_ = new LubyRestarts(unitRun);
    }

    void setGeometricRestarts(uint base = 100, double factor = 1.5) {
        restartPolicy_ = new GeometricRestarts(base, factor);
    }

    void disableRestarts() {
        restartPolicy_ = new NoRestarts();
    }

    void setConflictLimit(ulong limit) {
        conflictLimit_ = limit;
    }

    void setPropagationLimit(ulong limit) {
        propagationLimit_ = limit;
    }

    // ========================================================================
    // Solving API
    // ========================================================================

    Result solve() {
        stats_.reset();
        graph_.reset();
        watches_.clear();
        restartPolicy_.reset();
        queueHead_ = 0;

        clauses_ = clauses_[0 .. numOriginalClauses_];

        vsids_.initialize(numVars_);
        phases_.initialize(numVars_);

        foreach (i, clause; clauses_) {
            watches_.addClause(cast(uint)i, clause);
            foreach (lit; clause) {
                vsids_.bumpActivity(lit);
            }
        }

        if (clauses_.length == 0) {
            return Result.sat;
        }

        // Initial propagation for unit clauses
        foreach (i, clause; clauses_) {
            if (clause.length == 1) {
                if (!graph_.enqueue(clause[0], Reason.unit())) {
                    return Result.unsat;
                }
            }
        }

        return cdnl();
    }

    Result solve(Literal[] assumptions) {
        stats_.reset();
        graph_.reset();
        watches_.clear();
        restartPolicy_.reset();
        queueHead_ = 0;
        clauses_ = clauses_[0 .. numOriginalClauses_];

        vsids_.initialize(numVars_);
        phases_.initialize(numVars_);

        foreach (i, clause; clauses_) {
            watches_.addClause(cast(uint)i, clause);
            foreach (lit; clause) {
                vsids_.bumpActivity(lit);
            }
        }

        foreach (lit; assumptions) {
            if (!graph_.enqueue(lit, Reason.unit())) {
                return Result.unsat;
            }
        }

        auto conflict = propagate();
        if (conflict != -1) {
            return Result.unsat;
        }

        return cdnl();
    }

    // ========================================================================
    // Result Access API
    // ========================================================================

    LBool value(Var v) const {
        return graph_.value(v);
    }

    LBool value(Literal lit) const {
        return graph_.value(lit);
    }

    ref const(SolverStats) stats() const {
        return stats_;
    }

    uint numVars() const pure nothrow @nogc @safe {
        return numVars_;
    }

    size_t numClauses() const pure nothrow @nogc @safe {
        return clauses_.length;
    }

    size_t numLearnedClauses() const pure nothrow @nogc @safe {
        return clauses_.length - numOriginalClauses_;
    }

private:
    // ========================================================================
    // CDNL Implementation with VSIDS and Restarts
    // ========================================================================

    Result cdnl() {
        ulong iterations = 0;
        enum MAX_ITERATIONS = 10_000_000;

        while (iterations < MAX_ITERATIONS) {
            iterations++;

            auto conflictIdx = propagate();

            if (conflictIdx != -1) {
                stats_.conflicts++;
                restartPolicy_.onConflict(stats_);

                if (graph_.decisionLevel() == 0) {
                    return Result.unsat;
                }

                // Analyze conflict and learn clause
                auto learned = analyzeConflict1UIP(conflictIdx);

                if (learned.length == 0) {
                    graph_.backtrackTo(graph_.decisionLevel() - 1);
                    queueHead_ = graph_.numAssigned();
                    vsids_.rebuildAfterBacktrack(graph_, numVars_);
                    continue;
                }

                // Bump activities for variables in learned clause
                foreach (lit; learned) {
                    vsids_.bumpActivity(lit);
                }
                vsids_.decayActivities();

                // Compute backtrack level
                uint backLevel = 0;
                if (learned.length > 1) {
                    foreach (lit; learned[1 .. $]) {
                        auto lvl = graph_.level(lit.var);
                        if (lvl > backLevel) {
                            backLevel = lvl;
                        }
                    }
                }

                // Backtrack and update structures
                graph_.backtrackTo(backLevel);
                queueHead_ = graph_.numAssigned();
                vsids_.rebuildAfterBacktrack(graph_, numVars_);

                // Add learned clause
                auto clauseIdx = cast(uint)clauses_.length;
                clauses_ ~= learned;
                stats_.learnedClauses++;

                watches_.addClause(clauseIdx, clauses_[clauseIdx]);

                // Propagate asserting literal
                graph_.enqueue(learned[0], Reason.propagation(clauseIdx));
                phases_.savePhase(learned[0]);

            } else {
                // No conflict

                // Check for restart
                if (restartPolicy_.shouldRestart(stats_)) {
                    stats_.restarts++;
                    restartPolicy_.onRestart();

                    // Backtrack to level 0 (keep learned clauses)
                    graph_.backtrackTo(0);
                    queueHead_ = graph_.numAssigned();
                    vsids_.rebuildAfterBacktrack(graph_, numVars_);
                    continue;
                }

                // Check if complete
                if (allAssigned()) {
                    return Result.sat;
                }

                // Check limits
                if (stats_.conflicts >= conflictLimit_ ||
                    stats_.propagations >= propagationLimit_) {
                    return Result.unknown;
                }

                // Use VSIDS to pick next variable
                auto decision = vsids_.pickBranchVariable(graph_);
                if (!decision.isValid()) {
                    return Result.sat;
                }

                stats_.decisions++;
                graph_.newDecisionLevel();

                // Use phase saving to determine polarity
                auto lit = phases_.getLiteral(decision);
                graph_.decide(lit);
                phases_.savePhase(lit);
            }
        }

        return Result.unknown;
    }

    int propagate() {
        return propagateWatched(watches_, graph_, clauses_, queueHead_, stats_);
    }

    Literal[] analyzeConflict1UIP(int conflictClauseIdx) {
        import std.array : Appender;

        auto currentLevel = graph_.decisionLevel();
        if (currentLevel == 0) return [];

        bool[uint] seen;
        Appender!(Literal[]) learned;
        uint currentLevelCount = 0;

        foreach (lit; clauses_[conflictClauseIdx]) {
            auto v = lit.var;
            if (v.id in seen) continue;
            seen[v.id] = true;

            if (graph_.level(v) == currentLevel) {
                currentLevelCount++;
            } else if (graph_.level(v) > 0) {
                learned ~= ~lit;
            }
        }

        auto trail = graph_.trail();
        auto trailIdx = trail.length;

        while (currentLevelCount > 1 && trailIdx > 0) {
            trailIdx--;
            auto lit = trail[trailIdx];
            auto v = lit.var;

            if (!(v.id in seen)) continue;
            seen.remove(v.id);

            auto reason = graph_.reason(v);
            if (reason.type == Reason.Type.propagation && reason.clauseIdx < clauses_.length) {
                foreach (rlit; clauses_[reason.clauseIdx]) {
                    auto rv = rlit.var;
                    if (rv == v) continue;
                    if (rv.id in seen) continue;
                    seen[rv.id] = true;

                    if (graph_.level(rv) == currentLevel) {
                        currentLevelCount++;
                    } else if (graph_.level(rv) > 0) {
                        learned ~= ~rlit;
                    }
                }
            }

            if (graph_.level(v) == currentLevel) {
                currentLevelCount--;
            }
        }

        while (trailIdx > 0) {
            trailIdx--;
            auto lit = trail[trailIdx];
            if (lit.var.id in seen && graph_.level(lit.var) == currentLevel) {
                return [~lit] ~ learned[];
            }
        }

        return learned[];
    }

    bool allAssigned() const {
        return graph_.numAssigned() == numVars_;
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    auto solver = new Solver();
    auto x1 = solver.newVar();
    auto x2 = solver.newVar();

    solver.addClause([x1.pos(), x2.pos()]);
    solver.addClause([x1.neg(), x2.pos()]);

    auto result = solver.solve();
    assert(result == Result.sat);
    assert(solver.value(x2) == LBool.ltrue);
}

unittest {
    auto solver = new Solver();
    auto x1 = solver.newVar();

    solver.addClause([x1.pos()]);
    solver.addClause([x1.neg()]);

    auto result = solver.solve();
    assert(result == Result.unsat);
}

unittest {
    auto solver = new Solver();
    solver.newVar();
    assert(solver.solve() == Result.sat);
}

unittest {
    auto solver = new Solver();
    solver.loadDimacs("p cnf 2 2\n1 2 0\n-1 2 0\n");

    assert(solver.numVars == 2);
    assert(solver.numClauses == 2);
    assert(solver.solve() == Result.sat);
}

unittest {
    auto solver = new Solver();
    auto p1h1 = solver.newVar();
    auto p2h1 = solver.newVar();

    solver.addClause([p1h1.pos()]);
    solver.addClause([p2h1.pos()]);
    solver.addClause([p1h1.neg(), p2h1.neg()]);

    assert(solver.solve() == Result.unsat);
}

unittest {
    // Test with different restart policies
    auto solver = new Solver();
    solver.setGeometricRestarts(50, 2.0);

    auto vars = solver.newVars(5);
    import std.algorithm : map;
    import std.array : array;

    solver.addClause(vars.map!(v => v.pos()).array);
    assert(solver.solve() == Result.sat);
}

unittest {
    // Test with no restarts
    auto solver = new Solver();
    solver.disableRestarts();

    auto x = solver.newVar();
    solver.addClause([x.pos()]);
    assert(solver.solve() == Result.sat);
    assert(solver.stats.restarts == 0);
}
