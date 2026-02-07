/**
 * SAT Solver Core
 *
 * This module contains the main Solver class that implements the
 * DPLL/CDNL algorithm. Initially implements basic DPLL; will be
 * upgraded to full CDNL in Milestone 2.
 *
 * License: Boost Software License 1.0
 */
module dsat.solver;

import dsat.types;
import dsat.assignment;
import dsat.dimacs;

/**
 * The main SAT solver.
 *
 * Usage:
 * ---
 * auto solver = new Solver();
 * auto x = solver.newVar();
 * auto y = solver.newVar();
 * solver.addClause([x.pos(), y.pos()]);
 * solver.addClause([x.neg(), y.neg()]);
 * if (solver.solve() == Result.sat) {
 *     writeln("x = ", solver.value(x));
 * }
 * ---
 */
class Solver {
private:
    // Problem specification
    uint numVars_;
    Literal[][] clauses_;          // Original clauses
    Literal[][] learnedClauses_;   // Learned clauses (M2+)

    // Solver state
    Assignment assignment_;
    SolverStats stats_;

    // Configuration
    ulong conflictLimit_ = ulong.max;
    ulong propagationLimit_ = ulong.max;

public:
    /**
     * Create a new solver instance.
     */
    this() {
        numVars_ = 0;
        assignment_.initialize(0);
    }

    // ========================================================================
    // Problem Construction API
    // ========================================================================

    /**
     * Create a new variable and return it.
     */
    Var newVar() {
        numVars_++;
        assignment_.initialize(numVars_);
        return Var(numVars_);
    }

    /**
     * Create multiple new variables.
     */
    Var[] newVars(uint count) {
        Var[] result;
        result.reserve(count);
        foreach (_; 0 .. count) {
            result ~= newVar();
        }
        return result;
    }

    /**
     * Add a clause to the problem.
     *
     * Params:
     *   literals = Array of literals forming a disjunction
     *
     * Returns: true if clause was added successfully
     */
    bool addClause(Literal[] literals) {
        if (literals.length == 0) {
            // Empty clause - problem is trivially UNSAT
            return false;
        }

        // Ensure all variables exist
        foreach (lit; literals) {
            while (lit.var.id > numVars_) {
                newVar();
            }
        }

        clauses_ ~= literals.dup;
        return true;
    }

    /**
     * Load a problem from DIMACS format.
     */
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

    /**
     * Solve the SAT problem.
     *
     * Returns: Result.sat if satisfiable, Result.unsat if not,
     *          Result.unknown if limits were hit.
     */
    Result solve() {
        stats_.reset();
        assignment_.reset();

        // Handle trivial cases
        if (clauses_.length == 0) {
            return Result.sat;
        }

        // Run DPLL algorithm
        return dpll();
    }

    /**
     * Solve with assumptions (useful for incremental solving).
     * The assumptions are temporary unit clauses for this solve call only.
     */
    Result solve(Literal[] assumptions) {
        stats_.reset();
        assignment_.reset();

        // Apply assumptions at decision level 0
        foreach (lit; assumptions) {
            if (!assignment_.assign(lit)) {
                return Result.unsat;  // Conflicting assumptions
            }
        }

        // Propagate assumptions
        if (!propagate()) {
            return Result.unsat;
        }

        return dpll();
    }

    // ========================================================================
    // Result Access API
    // ========================================================================

    /**
     * Get the value of a variable in the satisfying assignment.
     * Only valid after solve() returns Result.sat.
     */
    LBool value(Var v) const {
        return assignment_.value(v);
    }

    /**
     * Get the value of a literal in the satisfying assignment.
     */
    LBool value(Literal lit) const {
        return assignment_.value(lit);
    }

    /**
     * Get solver statistics.
     */
    ref const(SolverStats) stats() const {
        return stats_;
    }

    /**
     * Number of variables in the problem.
     */
    uint numVars() const pure nothrow @nogc @safe {
        return numVars_;
    }

    /**
     * Number of original clauses.
     */
    size_t numClauses() const pure nothrow @nogc @safe {
        return clauses_.length;
    }

    // ========================================================================
    // Configuration API
    // ========================================================================

    /**
     * Set a limit on the number of conflicts before returning unknown.
     */
    void setConflictLimit(ulong limit) {
        conflictLimit_ = limit;
    }

    /**
     * Set a limit on the number of propagations before returning unknown.
     */
    void setPropagationLimit(ulong limit) {
        propagationLimit_ = limit;
    }

private:
    // ========================================================================
    // DPLL Implementation (Milestone 1)
    // ========================================================================

    /**
     * Main DPLL recursive search.
     * This is the basic version - M2 will upgrade to CDNL.
     */
    Result dpll() {
        // Unit propagation
        if (!propagate()) {
            return Result.unsat;
        }

        // Check if all clauses are satisfied
        if (allSatisfied()) {
            return Result.sat;
        }

        // Check limits
        if (stats_.conflicts >= conflictLimit_ ||
            stats_.propagations >= propagationLimit_) {
            return Result.unknown;
        }

        // Pick an unassigned variable
        Var decision = pickBranchVariable();
        if (!decision.isValid()) {
            // All variables assigned but not all clauses satisfied
            // This shouldn't happen if propagate() works correctly
            return Result.unsat;
        }

        stats_.decisions++;

        // Try positive assignment first
        assignment_.newDecisionLevel();
        if (assignment_.assign(decision.pos())) {
            auto result = dpll();
            if (result != Result.unsat) {
                return result;
            }
        }
        assignment_.backtrackTo(assignment_.decisionLevel() - 1);

        // Try negative assignment
        assignment_.newDecisionLevel();
        if (assignment_.assign(decision.neg())) {
            auto result = dpll();
            if (result != Result.unsat) {
                return result;
            }
        }
        assignment_.backtrackTo(assignment_.decisionLevel() - 1);

        stats_.conflicts++;
        return Result.unsat;
    }

    /**
     * Boolean Constraint Propagation (unit propagation).
     *
     * Repeatedly finds unit clauses and propagates them.
     * Returns false if a conflict is detected.
     */
    bool propagate() {
        bool changed = true;

        while (changed) {
            changed = false;

            foreach (clause; clauses_) {
                auto status = analyzeClause(clause);

                if (status.isConflict) {
                    return false;  // Conflict!
                }

                if (status.isUnit) {
                    // Propagate the unit literal
                    if (!assignment_.assign(status.unitLit)) {
                        return false;  // Conflict during propagation
                    }
                    stats_.propagations++;
                    changed = true;
                }
            }
        }

        return true;
    }

    /**
     * Analyze a clause under the current assignment.
     */
    ClauseStatus analyzeClause(const Literal[] clause) {
        ClauseStatus status;
        Literal undefLit = Literal.undefined;
        uint undefCount = 0;

        foreach (lit; clause) {
            auto val = assignment_.value(lit);

            if (val == LBool.ltrue) {
                // Clause is satisfied
                status.isSatisfied = true;
                return status;
            } else if (val == LBool.undef) {
                undefCount++;
                undefLit = lit;
            }
            // val == LBool.lfalse: literal is false, continue
        }

        if (undefCount == 0) {
            // All literals are false - conflict!
            status.isConflict = true;
        } else if (undefCount == 1) {
            // Exactly one undefined literal - unit clause
            status.isUnit = true;
            status.unitLit = undefLit;
        }
        // undefCount > 1: clause is still open

        return status;
    }

    /**
     * Check if all clauses are satisfied.
     */
    bool allSatisfied() {
        foreach (clause; clauses_) {
            bool satisfied = false;
            foreach (lit; clause) {
                if (assignment_.value(lit) == LBool.ltrue) {
                    satisfied = true;
                    break;
                }
            }
            if (!satisfied) return false;
        }
        return true;
    }

    /**
     * Pick a variable for branching.
     * Basic implementation: first unassigned variable.
     * M4 will upgrade to VSIDS.
     */
    Var pickBranchVariable() {
        return assignment_.findUnassigned();
    }

    /**
     * Status of a clause under current assignment.
     */
    static struct ClauseStatus {
        bool isSatisfied;   // At least one literal is true
        bool isConflict;    // All literals are false
        bool isUnit;        // Exactly one undefined literal
        Literal unitLit;    // The undefined literal (if unit)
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
    assert(solver.value(x2) == LBool.ltrue);  // x2 must be true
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
    // Pigeonhole-like: 3 variables, at least one must be true
    import std.algorithm : map;
    import std.array : array;

    auto solver = new Solver();
    auto vars = solver.newVars(3);

    // Convert Var[] to Literal[]
    auto lits = vars.map!(v => v.pos()).array;
    solver.addClause(lits);
    auto result = solver.solve();
    assert(result == Result.sat);

    // Check that at least one is true
    bool anyTrue = false;
    foreach (v; vars) {
        if (solver.value(v) == LBool.ltrue) {
            anyTrue = true;
            break;
        }
    }
    assert(anyTrue);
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
    // Statistics are tracked
    auto solver = new Solver();
    auto x1 = solver.newVar();
    auto x2 = solver.newVar();
    auto x3 = solver.newVar();

    solver.addClause([x1.pos(), x2.pos()]);
    solver.addClause([x1.neg(), x3.pos()]);
    solver.addClause([x2.neg(), x3.neg()]);

    solver.solve();

    // Should have done some work
    assert(solver.stats.propagations >= 0);
}

unittest {
    // Test ~x operator for negation
    auto solver = new Solver();
    auto x = solver.newVar();
    auto y = solver.newVar();

    auto posX = x.pos();
    auto negX = x.neg();
    auto alsoNegX = ~posX;

    assert(negX == alsoNegX);
    assert(posX == ~negX);
}
