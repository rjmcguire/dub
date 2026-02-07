/**
 * Restart Strategies for SAT Solvers
 *
 * Restarts help escape local search minimums by periodically
 * abandoning the current search and starting fresh (while
 * keeping learned clauses).
 *
 * Common strategies:
 * - Luby: Optimal for Las Vegas algorithms, sequence: 1,1,2,1,1,2,4,1,1,2,1,1,2,4,8,...
 * - Geometric: Multiply by factor each restart (e.g., 100, 150, 225, ...)
 * - Glucose: Based on LBD (Literal Block Distance) of learned clauses
 *
 * License: Boost Software License 1.0
 */
module dsat.restarts;

import dsat.types;

/**
 * The Luby sequence for optimal restart scheduling.
 *
 * Returns the i-th element of the Luby sequence (1-indexed).
 */
uint luby(uint i) pure nothrow @nogc @safe {
    // Find the largest power of 2 <= i+1
    uint k = 1;
    uint p = 1;
    while (p < i + 1) {
        k++;
        p *= 2;
    }

    // If i+1 is a power of 2, return 2^(k-1)
    if (p == i + 1) {
        return p / 2;
    }

    // Otherwise, recurse
    return luby(i - p / 2 + 1);
}

/**
 * Restart policy interface.
 */
interface RestartPolicy {
    /// Check if we should restart
    bool shouldRestart(ref const SolverStats stats);

    /// Called after a restart
    void onRestart();

    /// Called after a conflict
    void onConflict(ref const SolverStats stats);

    /// Reset the policy
    void reset();
}

/**
 * Luby-based restart policy.
 *
 * Restarts after luby(i) * unitRun conflicts.
 */
class LubyRestarts : RestartPolicy {
    private {
        uint unitRun_;
        uint restartCount_;
        ulong conflictsAtLastRestart_;
        ulong nextRestartConflicts_;
    }

    this(uint unitRun = 100) {
        unitRun_ = unitRun;
        reset();
    }

    override bool shouldRestart(ref const SolverStats stats) {
        return stats.conflicts >= nextRestartConflicts_;
    }

    override void onRestart() {
        restartCount_++;
        conflictsAtLastRestart_ = nextRestartConflicts_;
        nextRestartConflicts_ = conflictsAtLastRestart_ + luby(restartCount_) * unitRun_;
    }

    override void onConflict(ref const SolverStats stats) {
        // Nothing special needed
    }

    override void reset() {
        restartCount_ = 0;
        conflictsAtLastRestart_ = 0;
        nextRestartConflicts_ = unitRun_;
    }
}

/**
 * Geometric restart policy.
 *
 * Restarts after base * factor^i conflicts.
 */
class GeometricRestarts : RestartPolicy {
    private {
        uint base_;
        double factor_;
        uint restartCount_;
        ulong conflictsAtLastRestart_;
        double nextInterval_;
    }

    this(uint base = 100, double factor = 1.5) {
        base_ = base;
        factor_ = factor;
        reset();
    }

    override bool shouldRestart(ref const SolverStats stats) {
        return stats.conflicts >= conflictsAtLastRestart_ + cast(ulong)nextInterval_;
    }

    override void onRestart() {
        restartCount_++;
        conflictsAtLastRestart_ += cast(ulong)nextInterval_;
        nextInterval_ *= factor_;
    }

    override void onConflict(ref const SolverStats stats) {
        // Nothing special needed
    }

    override void reset() {
        restartCount_ = 0;
        conflictsAtLastRestart_ = 0;
        nextInterval_ = base_;
    }
}

/**
 * Glucose-style restart policy.
 *
 * Based on the "quality" of recent learned clauses measured by
 * their LBD (Literal Block Distance = number of different decision levels).
 *
 * Restarts when recent average LBD is significantly higher than global average.
 */
class GlucoseRestarts : RestartPolicy {
    private {
        double[] recentLBDs_;
        size_t lbdIdx_;
        double sumLBDs_;
        ulong totalConflicts_;
        uint windowSize_;
        double threshold_;
        bool windowFull_;
    }

    this(uint windowSize = 50, double threshold = 1.25) {
        windowSize_ = windowSize;
        threshold_ = threshold;
        recentLBDs_ = new double[](windowSize);
        reset();
    }

    override bool shouldRestart(ref const SolverStats stats) {
        if (!windowFull_ || totalConflicts_ < windowSize_ * 2) {
            return false;
        }

        double globalAvg = sumLBDs_ / totalConflicts_;
        double recentAvg = 0;
        foreach (lbd; recentLBDs_) {
            recentAvg += lbd;
        }
        recentAvg /= windowSize_;

        return recentAvg > globalAvg * threshold_;
    }

    override void onRestart() {
        // Optionally clear recent window
        recentLBDs_[] = 0;
        lbdIdx_ = 0;
        windowFull_ = false;
    }

    override void onConflict(ref const SolverStats stats) {
        // This would need LBD from the learned clause
        // For now, use a placeholder
    }

    /**
     * Record the LBD of a learned clause.
     */
    void recordLBD(uint lbd) {
        recentLBDs_[lbdIdx_] = lbd;
        lbdIdx_ = (lbdIdx_ + 1) % windowSize_;
        if (lbdIdx_ == 0) windowFull_ = true;
        sumLBDs_ += lbd;
        totalConflicts_++;
    }

    override void reset() {
        recentLBDs_[] = 0;
        lbdIdx_ = 0;
        sumLBDs_ = 0;
        totalConflicts_ = 0;
        windowFull_ = false;
    }
}

/**
 * No restarts policy (for testing or comparison).
 */
class NoRestarts : RestartPolicy {
    override bool shouldRestart(ref const SolverStats stats) {
        return false;
    }

    override void onRestart() {}
    override void onConflict(ref const SolverStats stats) {}
    override void reset() {}
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // Luby sequence: 1,1,2,1,1,2,4,1,1,2,1,1,2,4,8,...
    assert(luby(1) == 1);
    assert(luby(2) == 1);
    assert(luby(3) == 2);
    assert(luby(4) == 1);
    assert(luby(5) == 1);
    assert(luby(6) == 2);
    assert(luby(7) == 4);
    assert(luby(8) == 1);
}

unittest {
    // Luby restarts
    auto policy = new LubyRestarts(10);
    SolverStats stats;

    assert(!policy.shouldRestart(stats));
    stats.conflicts = 9;
    assert(!policy.shouldRestart(stats));
    stats.conflicts = 10;
    assert(policy.shouldRestart(stats));

    policy.onRestart();
    assert(!policy.shouldRestart(stats));  // Next at 10 + 10 = 20
    stats.conflicts = 20;
    assert(policy.shouldRestart(stats));

    policy.onRestart();
    assert(!policy.shouldRestart(stats));  // Next at 20 + 20 = 40
    stats.conflicts = 40;
    assert(policy.shouldRestart(stats));
}

unittest {
    // Geometric restarts
    auto policy = new GeometricRestarts(100, 2.0);
    SolverStats stats;

    stats.conflicts = 100;
    assert(policy.shouldRestart(stats));
    policy.onRestart();

    stats.conflicts = 299;
    assert(!policy.shouldRestart(stats));
    stats.conflicts = 300;
    assert(policy.shouldRestart(stats));
    policy.onRestart();

    // Next at 300 + 400 = 700
    stats.conflicts = 700;
    assert(policy.shouldRestart(stats));
}

unittest {
    // No restarts
    auto policy = new NoRestarts();
    SolverStats stats;
    stats.conflicts = 1_000_000;
    assert(!policy.shouldRestart(stats));
}
