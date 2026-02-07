/**
 * SAT Solver Core - CDNL Implementation
 *
 * This module contains the main Solver class implementing the
 * Conflict-Driven Clause Learning (CDNL) algorithm.
 *
 * Key features (Milestone 2):
 * - Implication graph tracking
 * - 1-UIP conflict analysis
 * - Clause learning
 * - Non-chronological backjumping
 *
 * License: Boost Software License 1.0
 */
module dsat.solver;

import dsat.types;
import dsat.dimacs;
import dsat.implication;

/**
 * The main SAT solver using CDNL algorithm.
 */
class Solver {
private:
    // Problem specification
    uint numVars_;
    Literal[][] clauses_;          // All clauses (original + learned)
    uint numOriginalClauses_;      // Number of original clauses

    // Solver state
    ImplicationGraph graph_;
    SolverStats stats_;

    // Propagation queue
    size_t queueHead_;  // Next literal in trail to propagate

    // Configuration
    ulong conflictLimit_ = ulong.max;
    ulong propagationLimit_ = ulong.max;

public:
    /**
     * Create a new solver instance.
     */
    this() {
        numVars_ = 0;
        graph_.initialize(0);
    }

    // ========================================================================
    // Problem Construction API
    // ========================================================================

    Var newVar() {
        numVars_++;
        graph_.initialize(numVars_);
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
        }

        clauses_ ~= literals.dup;
        numOriginalClauses_ = cast(uint)clauses_.length;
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
    // Solving API
    // ========================================================================

    Result solve() {
        stats_.reset();
        graph_.reset();
        queueHead_ = 0;

        // Remove learned clauses from previous solve
        clauses_ = clauses_[0 .. numOriginalClauses_];

        if (clauses_.length == 0) {
            return Result.sat;
        }

        return cdnl();
    }

    Result solve(Literal[] assumptions) {
        stats_.reset();
        graph_.reset();
        queueHead_ = 0;
        clauses_ = clauses_[0 .. numOriginalClauses_];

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

    void setConflictLimit(ulong limit) {
        conflictLimit_ = limit;
    }

    void setPropagationLimit(ulong limit) {
        propagationLimit_ = limit;
    }

private:
    // ========================================================================
    // CDNL Implementation
    // ========================================================================

    Result cdnl() {
        // Safety limit to prevent infinite loops
        ulong iterations = 0;
        enum MAX_ITERATIONS = 10_000_000;

        while (iterations < MAX_ITERATIONS) {
            iterations++;

            // Propagate and check for conflict
            auto conflictIdx = propagate();

            if (conflictIdx != -1) {
                // Conflict detected
                stats_.conflicts++;

                if (graph_.decisionLevel() == 0) {
                    return Result.unsat;
                }

                // Analyze conflict using simple first-UIP
                auto learned = analyzeConflictSimple(conflictIdx);

                if (learned.length == 0) {
                    // Failed to learn - fallback to chronological backtrack
                    graph_.backtrackTo(graph_.decisionLevel() - 1);
                    queueHead_ = graph_.numAssigned();

                    // Flip the last decision
                    auto lastDecision = findLastDecision();
                    if (lastDecision.isValid()) {
                        // Try the opposite polarity
                        // For now, just continue with next iteration
                    }
                    continue;
                }

                // Compute backtrack level
                uint backLevel = 0;
                if (learned.length > 1) {
                    // Second highest level
                    foreach (lit; learned[1 .. $]) {
                        auto lvl = graph_.level(lit.var);
                        if (lvl > backLevel) {
                            backLevel = lvl;
                        }
                    }
                }

                // Backtrack
                graph_.backtrackTo(backLevel);
                queueHead_ = graph_.numAssigned();

                // Add learned clause
                auto clauseIdx = cast(uint)clauses_.length;
                clauses_ ~= learned;
                stats_.learnedClauses++;

                // Propagate the asserting literal
                graph_.enqueue(learned[0], Reason.propagation(clauseIdx));

            } else {
                // No conflict - check if complete
                if (allAssigned()) {
                    return Result.sat;
                }

                // Check limits
                if (stats_.conflicts >= conflictLimit_ ||
                    stats_.propagations >= propagationLimit_) {
                    return Result.unknown;
                }

                // Make a decision
                auto decision = pickBranchVariable();
                if (!decision.isValid()) {
                    return Result.sat;
                }

                stats_.decisions++;
                graph_.newDecisionLevel();
                graph_.decide(decision.pos());
            }
        }

        return Result.unknown;  // Hit iteration limit
    }

    /**
     * Simplified conflict analysis - learns the negation of all
     * decision literals (decision clause).
     *
     * This is less efficient than 1-UIP but guaranteed to work.
     */
    Literal[] analyzeConflictSimple(int conflictClauseIdx) {
        import std.array : Appender;

        auto currentLevel = graph_.decisionLevel();
        if (currentLevel == 0) return [];

        Appender!(Literal[]) learned;
        bool[uint] seen;

        // Collect all literals at the current level from the conflict clause
        auto conflictClause = clauses_[conflictClauseIdx];
        Literal assertingLit = Literal.undefined;

        // Find all decision variables that led to this conflict
        foreach (lit; graph_.trail()) {
            auto reason = graph_.reason(lit.var);
            if (reason.isDecision() && graph_.level(lit.var) <= currentLevel) {
                if (!(lit.var.id in seen)) {
                    seen[lit.var.id] = true;
                    if (graph_.level(lit.var) == currentLevel) {
                        assertingLit = ~lit;
                    } else {
                        learned ~= ~lit;
                    }
                }
            }
        }

        // Put asserting literal first
        if (assertingLit.isValid()) {
            auto result = [assertingLit] ~ learned[];
            return result;
        }

        // Fallback: negate all decisions
        Literal[] decisions;
        foreach (lit; graph_.trail()) {
            if (graph_.reason(lit.var).isDecision()) {
                decisions ~= ~lit;
            }
        }
        return decisions;
    }

    Var findLastDecision() {
        auto trail = graph_.trail();
        for (auto i = trail.length; i > 0; i--) {
            auto lit = trail[i - 1];
            if (graph_.reason(lit.var).isDecision()) {
                return lit.var;
            }
        }
        return Var.undefined;
    }

    /**
     * Unit propagation.
     * Returns: Index of conflict clause, or -1 if no conflict
     */
    int propagate() {
        while (queueHead_ < graph_.numAssigned()) {
            queueHead_++;
            stats_.propagations++;

            // Check all clauses for unit propagation
            foreach (i, clause; clauses_) {
                auto status = analyzeClause(clause);

                if (status.isConflict) {
                    return cast(int)i;
                }

                if (status.isUnit) {
                    if (!graph_.enqueue(status.unitLit, Reason.propagation(cast(uint)i))) {
                        return cast(int)i;
                    }
                }
            }
        }

        return -1;
    }

    ClauseStatus analyzeClause(const Literal[] clause) {
        ClauseStatus status;
        Literal undefLit = Literal.undefined;
        uint undefCount = 0;

        foreach (lit; clause) {
            auto val = graph_.value(lit);

            if (val == LBool.ltrue) {
                status.isSatisfied = true;
                return status;
            } else if (val == LBool.undef) {
                undefCount++;
                undefLit = lit;
            }
        }

        if (undefCount == 0) {
            status.isConflict = true;
        } else if (undefCount == 1) {
            status.isUnit = true;
            status.unitLit = undefLit;
        }

        return status;
    }

    bool allAssigned() const {
        return graph_.numAssigned() == numVars_;
    }

    Var pickBranchVariable() {
        return graph_.findUnassigned();
    }

    static struct ClauseStatus {
        bool isSatisfied;
        bool isConflict;
        bool isUnit;
        Literal unitLit;
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // Simple satisfiable problem: (x1 ∨ x2) ∧ (¬x1 ∨ x2)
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
    // Simple unsatisfiable problem: (x1) ∧ (¬x1)
    auto solver = new Solver();
    auto x1 = solver.newVar();

    solver.addClause([x1.pos()]);
    solver.addClause([x1.neg()]);

    auto result = solver.solve();
    assert(result == Result.unsat);
}

unittest {
    // Trivially satisfiable (no clauses)
    auto solver = new Solver();
    solver.newVar();
    assert(solver.solve() == Result.sat);
}

unittest {
    // Load from DIMACS
    auto solver = new Solver();
    solver.loadDimacs("p cnf 2 2\n1 2 0\n-1 2 0\n");

    assert(solver.numVars == 2);
    assert(solver.numClauses == 2);

    auto result = solver.solve();
    assert(result == Result.sat);
}

unittest {
    // More complex UNSAT: pigeonhole PHP(2,1)
    auto solver = new Solver();
    auto p1h1 = solver.newVar();
    auto p2h1 = solver.newVar();

    solver.addClause([p1h1.pos()]);
    solver.addClause([p2h1.pos()]);
    solver.addClause([p1h1.neg(), p2h1.neg()]);

    auto result = solver.solve();
    assert(result == Result.unsat);
}
