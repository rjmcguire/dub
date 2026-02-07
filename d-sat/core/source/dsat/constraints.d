/**
 * Pseudo-Boolean and Cardinality Constraints
 *
 * This module provides high-level constraint encodings that are
 * translated into CNF clauses for the solver.
 *
 * Supported constraints:
 * - At-most-k: At most k of the given literals can be true
 * - At-least-k: At least k of the given literals must be true
 * - Exactly-k: Exactly k of the given literals must be true
 * - Implies: If a then b
 * - If-then-else: If c then a else b
 *
 * Encoding strategies:
 * - Naive: Simple but exponential for large k
 * - Sequential counter: O(n*k) clauses, good balance
 * - Totalizer: O(n*log²n) for large constraints
 *
 * License: Boost Software License 1.0
 */
module dsat.constraints;

import dsat.types;
import dsat.solver;

/**
 * Constraint builder for adding high-level constraints to a solver.
 */
struct ConstraintBuilder {
    private Solver solver_;

    this(Solver solver) {
        solver_ = solver;
    }

    // ========================================================================
    // Basic Logical Constraints
    // ========================================================================

    /**
     * Add implication: a → b
     * Equivalent to clause (¬a ∨ b)
     */
    void addImplication(Literal a, Literal b) {
        solver_.addClause([~a, b]);
    }

    /**
     * Add equivalence: a ↔ b
     * Equivalent to (a → b) ∧ (b → a)
     */
    void addEquivalence(Literal a, Literal b) {
        solver_.addClause([~a, b]);
        solver_.addClause([a, ~b]);
    }

    /**
     * Add XOR: a ⊕ b (exactly one of a, b is true)
     */
    void addXor(Literal a, Literal b) {
        solver_.addClause([a, b]);
        solver_.addClause([~a, ~b]);
    }

    /**
     * Add if-then-else: result = (cond ? thenLit : elseLit)
     */
    void addITE(Literal result, Literal cond, Literal thenLit, Literal elseLit) {
        // result = (cond ∧ thenLit) ∨ (¬cond ∧ elseLit)
        // Encoded as:
        // ¬cond ∨ ¬thenLit ∨ result
        // ¬cond ∨ thenLit ∨ ¬result
        // cond ∨ ¬elseLit ∨ result
        // cond ∨ elseLit ∨ ¬result
        solver_.addClause([~cond, ~thenLit, result]);
        solver_.addClause([~cond, thenLit, ~result]);
        solver_.addClause([cond, ~elseLit, result]);
        solver_.addClause([cond, elseLit, ~result]);
    }

    // ========================================================================
    // Cardinality Constraints
    // ========================================================================

    /**
     * At-most-one constraint: at most one of the literals can be true.
     *
     * Uses pairwise encoding for small n, ladder encoding for larger n.
     */
    void addAtMostOne(Literal[] lits) {
        if (lits.length <= 1) return;

        if (lits.length <= 5) {
            // Pairwise encoding: O(n²) clauses
            foreach (i; 0 .. lits.length) {
                foreach (j; i + 1 .. lits.length) {
                    solver_.addClause([~lits[i], ~lits[j]]);
                }
            }
        } else {
            // Commander/ladder encoding for larger sets
            addAtMostOneLadder(lits);
        }
    }

    /**
     * Exactly-one constraint: exactly one literal must be true.
     */
    void addExactlyOne(Literal[] lits) {
        // At least one
        solver_.addClause(lits.dup);
        // At most one
        addAtMostOne(lits);
    }

    /**
     * At-most-k constraint: at most k of the literals can be true.
     *
     * Uses sequential counter encoding.
     */
    void addAtMostK(Literal[] lits, uint k) {
        if (k >= lits.length) return;  // Always satisfied
        if (k == 0) {
            // All must be false
            foreach (lit; lits) {
                solver_.addClause([~lit]);
            }
            return;
        }
        if (k == 1) {
            addAtMostOne(lits);
            return;
        }

        // Sequential counter encoding
        addSequentialCounter(lits, k, false);
    }

    /**
     * At-least-k constraint: at least k of the literals must be true.
     */
    void addAtLeastK(Literal[] lits, uint k) {
        if (k == 0) return;  // Always satisfied
        if (k > lits.length) {
            // Unsatisfiable - add empty clause
            solver_.addClause([]);
            return;
        }
        if (k == lits.length) {
            // All must be true
            foreach (lit; lits) {
                solver_.addClause([lit]);
            }
            return;
        }

        // At-least-k is equivalent to at-most-(n-k) of negations
        Literal[] negated;
        negated.reserve(lits.length);
        foreach (lit; lits) {
            negated ~= ~lit;
        }
        addAtMostK(negated, cast(uint)(lits.length - k));
    }

    /**
     * Exactly-k constraint: exactly k of the literals must be true.
     */
    void addExactlyK(Literal[] lits, uint k) {
        addAtMostK(lits, k);
        addAtLeastK(lits, k);
    }

private:
    /**
     * Ladder encoding for at-most-one.
     * Uses n-1 auxiliary variables and 3(n-1) clauses.
     */
    void addAtMostOneLadder(Literal[] lits) {
        auto n = lits.length;
        if (n <= 1) return;

        // Create auxiliary variables
        Var[] aux;
        aux.reserve(n - 1);
        foreach (_; 0 .. n - 1) {
            aux ~= solver_.newVar();
        }

        // First element
        solver_.addClause([~lits[0], aux[0].pos()]);

        // Middle elements
        foreach (i; 1 .. n - 1) {
            solver_.addClause([~lits[i], aux[i].pos()]);
            solver_.addClause([~aux[i-1].pos(), aux[i].pos()]);
            solver_.addClause([~lits[i], ~aux[i-1].pos()]);
        }

        // Last element
        solver_.addClause([~lits[n-1], ~aux[n-2].pos()]);
    }

    /**
     * Sequential counter encoding for at-most-k / at-least-k.
     *
     * Creates a "counting network" of auxiliary variables.
     */
    void addSequentialCounter(Literal[] lits, uint k, bool atLeast) {
        auto n = cast(uint)lits.length;
        if (n == 0 || k == 0) return;

        // Create counter variables: s[i][j] means "at least j of first i lits are true"
        Var[][] s = new Var[][](n);
        foreach (i; 0 .. n) {
            s[i] = new Var[](k);
            foreach (j; 0 .. k) {
                s[i][j] = solver_.newVar();
            }
        }

        // Base case: s[0][0] ↔ lits[0]
        solver_.addClause([~lits[0], s[0][0].pos()]);
        solver_.addClause([lits[0], ~s[0][0].pos()]);

        // s[0][j] = false for j > 0
        foreach (j; 1 .. k) {
            solver_.addClause([~s[0][j].pos()]);
        }

        // Inductive case
        foreach (i; 1 .. n) {
            // s[i][0] ↔ s[i-1][0] ∨ lits[i]
            solver_.addClause([~s[i-1][0].pos(), s[i][0].pos()]);
            solver_.addClause([~lits[i], s[i][0].pos()]);
            solver_.addClause([s[i-1][0].pos(), lits[i], ~s[i][0].pos()]);

            foreach (j; 1 .. k) {
                // s[i][j] ↔ s[i-1][j] ∨ (s[i-1][j-1] ∧ lits[i])
                solver_.addClause([~s[i-1][j].pos(), s[i][j].pos()]);
                solver_.addClause([~s[i-1][j-1].pos(), ~lits[i], s[i][j].pos()]);
                solver_.addClause([s[i-1][j].pos(), s[i-1][j-1].pos(), ~s[i][j].pos()]);
                solver_.addClause([s[i-1][j].pos(), lits[i], ~s[i][j].pos()]);
            }
        }

        // At-most-k: ¬s[n-1][k-1] ∨ ¬lits[i] for remaining literals
        // Simplified: if we have k true, no more can be true
        foreach (i; k .. n) {
            solver_.addClause([~s[i-1][k-1].pos(), ~lits[i]]);
        }
    }
}

/**
 * Convenience function to get a constraint builder for a solver.
 */
ConstraintBuilder constraints(Solver solver) {
    return ConstraintBuilder(solver);
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // At-most-one with pairwise
    auto solver = new Solver();
    auto x = solver.newVars(3);

    auto cb = constraints(solver);
    import std.algorithm : map;
    import std.array : array;
    cb.addAtMostOne(x.map!(v => v.pos()).array);

    // Should be satisfiable
    assert(solver.solve() == Result.sat);

    // Count how many are true
    int trueCount = 0;
    foreach (v; x) {
        if (solver.value(v) == LBool.ltrue) trueCount++;
    }
    assert(trueCount <= 1);
}

unittest {
    // Exactly-one
    auto solver = new Solver();
    auto x = solver.newVars(4);

    auto cb = constraints(solver);
    import std.algorithm : map;
    import std.array : array;
    cb.addExactlyOne(x.map!(v => v.pos()).array);

    assert(solver.solve() == Result.sat);

    int trueCount = 0;
    foreach (v; x) {
        if (solver.value(v) == LBool.ltrue) trueCount++;
    }
    assert(trueCount == 1);
}

unittest {
    // At-most-k (k=2)
    auto solver = new Solver();
    auto x = solver.newVars(5);

    auto cb = constraints(solver);
    import std.algorithm : map;
    import std.array : array;

    // Force at least 2 to be true
    solver.addClause([x[0].pos(), x[1].pos()]);
    solver.addClause([x[2].pos(), x[3].pos()]);

    cb.addAtMostK(x.map!(v => v.pos()).array, 2);

    assert(solver.solve() == Result.sat);

    int trueCount = 0;
    foreach (v; x) {
        if (solver.value(v) == LBool.ltrue) trueCount++;
    }
    assert(trueCount <= 2);
}

unittest {
    // At-least-k (k=3)
    auto solver = new Solver();
    auto x = solver.newVars(5);

    auto cb = constraints(solver);
    import std.algorithm : map;
    import std.array : array;
    cb.addAtLeastK(x.map!(v => v.pos()).array, 3);

    assert(solver.solve() == Result.sat);

    int trueCount = 0;
    foreach (v; x) {
        if (solver.value(v) == LBool.ltrue) trueCount++;
    }
    assert(trueCount >= 3);
}

unittest {
    // Implication
    auto solver = new Solver();
    auto a = solver.newVar();
    auto b = solver.newVar();

    auto cb = constraints(solver);
    cb.addImplication(a.pos(), b.pos());

    // Force a to be true
    solver.addClause([a.pos()]);

    assert(solver.solve() == Result.sat);
    assert(solver.value(b) == LBool.ltrue);  // b must be true too
}

unittest {
    // Equivalence
    auto solver = new Solver();
    auto a = solver.newVar();
    auto b = solver.newVar();

    auto cb = constraints(solver);
    cb.addEquivalence(a.pos(), b.pos());

    solver.addClause([a.pos()]);  // Force a true

    assert(solver.solve() == Result.sat);
    assert(solver.value(a) == solver.value(b));
}

unittest {
    // XOR
    auto solver = new Solver();
    auto a = solver.newVar();
    auto b = solver.newVar();

    auto cb = constraints(solver);
    cb.addXor(a.pos(), b.pos());

    assert(solver.solve() == Result.sat);
    assert(solver.value(a) != solver.value(b));
}
