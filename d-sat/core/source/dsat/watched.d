/**
 * Two-Watched Literals (2WL) for Efficient Unit Propagation
 *
 * The key insight: we only need to detect when a clause becomes unit.
 * A clause becomes unit when all but one literal is false.
 *
 * Strategy: For each clause, "watch" two literals. As long as both
 * watched literals are not false, the clause cannot be unit or conflict.
 * When a watched literal becomes false, find a new non-false literal to watch.
 * If no such literal exists, the clause is either unit or conflict.
 *
 * This gives O(1) amortized time per propagation instead of O(clauses).
 *
 * License: Boost Software License 1.0
 */
module dsat.watched;

import dsat.types;
import dsat.implication;

/**
 * A watcher entry linking a literal to a clause.
 */
struct Watcher {
    uint clauseIdx;     // Index of the clause being watched
    Literal blocker;    // The other watched literal (optimization)

    this(uint idx, Literal blocker) pure nothrow @nogc @safe {
        this.clauseIdx = idx;
        this.blocker = blocker;
    }
}

/**
 * Manages watched literals for all clauses.
 */
struct WatchedLiterals {
    private {
        Watcher[][] watches_;  // watches_[lit.toIndex()] = list of watchers
        uint numVars_;
    }

    /**
     * Initialize for n variables.
     */
    void initialize(uint numVars) {
        numVars_ = numVars;
        // Each variable has 2 literals (positive and negative)
        // Index 0 and 1 are for undefined literals, so we need 2*(numVars+1)
        watches_ = new Watcher[][](2 * (numVars + 1));
    }

    /**
     * Add a clause with watched literals.
     *
     * For clauses with >= 2 literals, watches the first two.
     * For unit clauses, only one literal can be watched.
     *
     * Params:
     *   clauseIdx = Index of the clause in the clause database
     *   clause = The literals in the clause (must have length >= 1)
     */
    void addClause(uint clauseIdx, Literal[] clause) {
        if (clause.length == 0) return;

        if (clause.length == 1) {
            // Unit clause - only watch the one literal
            watches_[clause[0].toIndex()] ~= Watcher(clauseIdx, clause[0]);
        } else {
            // Watch first two literals
            // When lit[0] becomes false, we look for a replacement
            // The blocker is lit[1] - if blocker is true, clause is satisfied
            watches_[clause[0].negated().toIndex()] ~= Watcher(clauseIdx, clause[1]);
            watches_[clause[1].negated().toIndex()] ~= Watcher(clauseIdx, clause[0]);
        }
    }

    /**
     * Get watchers for a literal.
     * These are clauses where ~lit is being watched.
     */
    ref Watcher[] getWatchers(Literal lit) return {
        return watches_[lit.toIndex()];
    }

    /**
     * Clear all watches.
     */
    void clear() {
        foreach (ref w; watches_) {
            w.length = 0;
        }
    }
}

/**
 * Propagate using two-watched literals.
 *
 * When a literal p is assigned true (i.e., ~p becomes false),
 * we need to update all clauses watching ~p.
 *
 * Returns: Index of conflict clause, or -1 if no conflict
 */
int propagateWatched(
    ref WatchedLiterals watches,
    ref ImplicationGraph graph,
    ref Literal[][] clauses,
    ref size_t queueHead,
    ref SolverStats stats
) {
    while (queueHead < graph.numAssigned()) {
        auto p = graph.trail()[queueHead];  // p was just assigned true
        queueHead++;
        stats.propagations++;

        auto falseLit = p;  // ~p is now false, so we check watchers of p
        auto watcherList = &watches.getWatchers(falseLit);

        size_t i = 0;
        size_t j = 0;

        while (i < watcherList.length) {
            auto w = (*watcherList)[i];
            auto clauseIdx = w.clauseIdx;

            // Optimization: if blocker is true, clause is satisfied
            if (graph.value(w.blocker) == LBool.ltrue) {
                (*watcherList)[j] = (*watcherList)[i];
                j++;
                i++;
                continue;
            }

            auto clause = clauses[clauseIdx];
            if (clause.length < 2) {
                // Unit clause - shouldn't happen in normal flow
                (*watcherList)[j] = (*watcherList)[i];
                j++;
                i++;
                continue;
            }

            // Make sure the false literal is at position 1
            if (clause[0].negated() == falseLit) {
                // Swap clause[0] and clause[1]
                auto tmp = clause[0];
                clause[0] = clause[1];
                clause[1] = tmp;
                clauses[clauseIdx] = clause;
            }

            // Look for a new literal to watch
            auto firstLit = clause[0];
            if (graph.value(firstLit) == LBool.ltrue) {
                // Clause is satisfied
                (*watcherList)[j] = Watcher(clauseIdx, firstLit);
                j++;
                i++;
                continue;
            }

            // Search for a non-false literal to watch
            bool foundNew = false;
            foreach (k; 2 .. clause.length) {
                auto lit = clause[k];
                if (graph.value(lit) != LBool.lfalse) {
                    // Swap with position 1 and update watch
                    clause[1] = lit;
                    clause[k] = falseLit.negated();
                    clauses[clauseIdx] = clause;

                    watches.getWatchers(lit.negated()) ~=
                        Watcher(clauseIdx, firstLit);
                    foundNew = true;
                    break;
                }
            }

            if (foundNew) {
                // We don't keep this watcher
                i++;
                continue;
            }

            // No replacement found - clause is unit or conflict
            (*watcherList)[j] = (*watcherList)[i];
            j++;
            i++;

            if (graph.value(firstLit) == LBool.lfalse) {
                // Conflict! All literals are false
                // Copy remaining watchers
                while (i < watcherList.length) {
                    (*watcherList)[j] = (*watcherList)[i];
                    j++;
                    i++;
                }
                watcherList.length = j;
                return cast(int)clauseIdx;
            } else {
                // Unit clause - propagate firstLit
                if (!graph.enqueue(firstLit, Reason.propagation(clauseIdx))) {
                    // Conflict during enqueue
                    while (i < watcherList.length) {
                        (*watcherList)[j] = (*watcherList)[i];
                        j++;
                        i++;
                    }
                    watcherList.length = j;
                    return cast(int)clauseIdx;
                }
            }
        }

        watcherList.length = j;
    }

    return -1;  // No conflict
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // Basic watch initialization
    WatchedLiterals w;
    w.initialize(5);

    Literal[] clause = [Var(1).pos(), Var(2).neg(), Var(3).pos()];
    w.addClause(0, clause);

    // Check that watches were set up for negations of first two literals
    assert(w.getWatchers(Var(1).neg()).length == 1);
    assert(w.getWatchers(Var(2).pos()).length == 1);
}

unittest {
    // Propagation with watched literals
    WatchedLiterals w;
    w.initialize(3);

    ImplicationGraph g;
    g.initialize(3);

    // Clause: (x1 ∨ x2 ∨ x3)
    Literal[][] clauses = [[Var(1).pos(), Var(2).pos(), Var(3).pos()]];
    w.addClause(0, clauses[0]);

    SolverStats stats;
    size_t queueHead = 0;

    // Assign x1 = false
    g.newDecisionLevel();
    g.enqueue(Var(1).neg(), Reason.decision());

    auto conflict = propagateWatched(w, g, clauses, queueHead, stats);
    assert(conflict == -1);  // No conflict with 2 remaining

    // Assign x2 = false
    g.enqueue(Var(2).neg(), Reason.decision());
    conflict = propagateWatched(w, g, clauses, queueHead, stats);
    assert(conflict == -1);  // x3 should be propagated

    // x3 should be true now
    assert(g.value(Var(3)) == LBool.ltrue);
}
