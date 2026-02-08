/**
 * Clause Database with LBD Tracking and Deletion
 *
 * This module provides efficient clause storage with:
 * - LBD (Literal Block Distance) tracking for clause quality
 * - Clause activity for VSIDS-style clause selection
 * - Periodic deletion of low-quality learned clauses
 *
 * LBD = number of different decision levels in a clause.
 * Lower LBD = higher quality (clause is more "glue-like").
 *
 * License: Boost Software License 1.0
 */
module dsat.clausedb;

import dsat.types;
import dsat.implication;

/**
 * Enhanced clause with metadata for deletion heuristics.
 */
struct ClauseInfo {
    Literal[] literals;
    uint lbd;              // Literal Block Distance
    double activity;       // For clause VSIDS
    bool learned;          // Was this learned during search?
    bool locked;           // Is this clause a reason for a current assignment?

    this(Literal[] lits, bool isLearned = false) {
        literals = lits;
        learned = isLearned;
        lbd = 0;
        activity = 0;
        locked = false;
    }
}

/**
 * Clause database with deletion support.
 */
struct ClauseDatabase {
    private {
        ClauseInfo[] clauses_;
        uint numOriginal_;
        double clauseActivityIncr_ = 1.0;
        double clauseDecay_ = 0.999;

        // Deletion parameters
        uint maxLearned_ = 10_000;
        double deletionRatio_ = 0.5;
    }

    /**
     * Initialize the clause database.
     */
    void initialize() {
        clauses_.length = 0;
        numOriginal_ = 0;
        clauseActivityIncr_ = 1.0;
    }

    /**
     * Add an original (problem) clause.
     */
    uint addOriginal(Literal[] lits) {
        auto idx = cast(uint)clauses_.length;
        clauses_ ~= ClauseInfo(lits.dup, false);
        numOriginal_ = cast(uint)clauses_.length;
        return idx;
    }

    /**
     * Add a learned clause with LBD.
     */
    uint addLearned(Literal[] lits, uint lbd) {
        auto idx = cast(uint)clauses_.length;
        clauses_ ~= ClauseInfo(lits.dup, true);
        clauses_[idx].lbd = lbd;
        clauses_[idx].activity = clauseActivityIncr_;
        return idx;
    }

    /**
     * Get clause by index.
     */
    ref ClauseInfo opIndex(size_t idx) return {
        return clauses_[idx];
    }

    /**
     * Get clause literals (const).
     */
    const(Literal)[] literals(size_t idx) const {
        return clauses_[idx].literals;
    }

    /**
     * Number of clauses.
     */
    size_t length() const pure nothrow @nogc @safe {
        return clauses_.length;
    }

    /**
     * Number of learned clauses.
     */
    size_t numLearned() const pure nothrow @nogc @safe {
        return clauses_.length - numOriginal_;
    }

    /**
     * Bump activity of a clause.
     */
    void bumpActivity(uint idx) {
        clauses_[idx].activity += clauseActivityIncr_;

        // Rescale if too large
        if (clauses_[idx].activity > 1e20) {
            foreach (ref c; clauses_) {
                c.activity *= 1e-20;
            }
            clauseActivityIncr_ *= 1e-20;
        }
    }

    /**
     * Decay all clause activities.
     */
    void decayActivities() {
        clauseActivityIncr_ /= clauseDecay_;
    }

    /**
     * Mark a clause as locked (used as reason for current assignment).
     */
    void lock(uint idx) {
        clauses_[idx].locked = true;
    }

    /**
     * Unlock all clauses (call after backtracking).
     */
    void unlockAll() {
        foreach (ref c; clauses_) {
            c.locked = false;
        }
    }

    /**
     * Check if clause deletion is needed.
     */
    bool shouldDeleteClauses() const {
        return numLearned() > maxLearned_;
    }

    /**
     * Delete half of the low-quality learned clauses.
     *
     * Keeps:
     * - All original clauses
     * - Locked clauses (reasons for current assignments)
     * - Binary learned clauses
     * - Top half by activity/LBD score
     *
     * Returns: Number of clauses deleted
     */
    uint deleteClauses() {
        import std.algorithm : sort, remove, SwapStrategy;

        if (numLearned() == 0) return 0;

        // Calculate score for each learned clause
        // Lower is better (will be kept)
        static double score(ref ClauseInfo c) {
            if (!c.learned) return -1e30;  // Keep originals
            if (c.locked) return -1e30;     // Keep locked
            if (c.literals.length <= 2) return -1e30;  // Keep binaries

            // LBD weighted by activity (lower LBD, higher activity = keep)
            return c.lbd / (c.activity + 1e-10);
        }

        // Sort by score (ascending, so worst clauses last)
        auto indices = new size_t[](clauses_.length);
        foreach (i, ref idx; indices) idx = i;

        indices.sort!((a, b) => score(clauses_[a]) < score(clauses_[b]));

        // Mark bottom half for deletion
        auto toDelete = cast(uint)(numLearned() * deletionRatio_);
        bool[] keep = new bool[](clauses_.length);
        keep[] = true;

        uint deleted = 0;
        foreach_reverse (idx; indices) {
            if (deleted >= toDelete) break;
            if (clauses_[idx].learned && !clauses_[idx].locked &&
                clauses_[idx].literals.length > 2) {
                keep[idx] = false;
                deleted++;
            }
        }

        // Compact the clause array
        // Note: This invalidates clause indices! Caller must rebuild watches.
        size_t j = 0;
        foreach (i, ref c; clauses_) {
            if (keep[i]) {
                if (i != j) {
                    clauses_[j] = c;
                }
                j++;
            }
        }
        clauses_.length = j;

        return deleted;
    }

    /**
     * Iterate over all clauses.
     */
    int opApply(scope int delegate(size_t, ref ClauseInfo) dg) {
        foreach (i, ref c; clauses_) {
            if (auto r = dg(i, c)) return r;
        }
        return 0;
    }

    /**
     * Set deletion parameters.
     */
    void setDeletionParams(uint maxLearned, double deletionRatio) {
        maxLearned_ = maxLearned;
        deletionRatio_ = deletionRatio;
    }
}

/**
 * Compute LBD (Literal Block Distance) of a clause.
 *
 * LBD = number of different decision levels among the clause's literals.
 */
uint computeLBD(const Literal[] clause, ref const ImplicationGraph graph) {
    if (clause.length <= 1) return cast(uint)clause.length;

    bool[uint] levels;
    foreach (lit; clause) {
        auto lvl = graph.level(lit.var);
        levels[lvl] = true;
    }
    return cast(uint)levels.length;
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    ClauseDatabase db;
    db.initialize();

    // Add original clauses
    auto c1 = db.addOriginal([Var(1).pos(), Var(2).neg()]);
    auto c2 = db.addOriginal([Var(3).pos()]);

    assert(db.length == 2);
    assert(db.numLearned() == 0);

    // Add learned clauses
    auto c3 = db.addLearned([Var(1).neg(), Var(2).pos(), Var(3).neg()], 2);
    auto c4 = db.addLearned([Var(4).pos(), Var(5).neg()], 1);

    assert(db.length == 4);
    assert(db.numLearned() == 2);

    // Check LBD
    assert(db[c3].lbd == 2);
    assert(db[c4].lbd == 1);
}

unittest {
    // LBD computation
    ImplicationGraph g;
    g.initialize(5);

    g.newDecisionLevel();
    g.decide(Var(1).pos());

    g.newDecisionLevel();
    g.decide(Var(2).pos());
    g.enqueue(Var(3).neg(), Reason.propagation(0));

    // Clause with vars at levels 1 and 2
    auto clause = [Var(1).neg(), Var(2).neg(), Var(3).pos()];
    auto lbd = computeLBD(clause, g);
    assert(lbd == 2);  // Two different levels
}

unittest {
    // Clause activity
    ClauseDatabase db;
    db.initialize();

    auto c1 = db.addLearned([Var(1).pos()], 1);
    auto c2 = db.addLearned([Var(2).pos()], 1);

    db.bumpActivity(c1);
    db.bumpActivity(c1);
    db.bumpActivity(c2);

    assert(db[c1].activity > db[c2].activity);
}
