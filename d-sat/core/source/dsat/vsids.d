/**
 * VSIDS: Variable State Independent Decaying Sum
 *
 * A heuristic for selecting decision variables that prioritizes
 * variables involved in recent conflicts.
 *
 * Key ideas:
 * 1. Each variable has an "activity" score
 * 2. When a variable appears in a learned clause, bump its activity
 * 3. Periodically decay all activities (recent conflicts matter more)
 * 4. Always pick the unassigned variable with highest activity
 *
 * This dramatically improves solving time on structured problems.
 *
 * License: Boost Software License 1.0
 */
module dsat.vsids;

import dsat.types;
import dsat.implication;

/**
 * VSIDS variable ordering heuristic.
 */
struct VSIDS {
    private {
        double[] activity_;      // Activity score per variable
        double activityIncr_;    // Current increment value
        double decayFactor_;     // Decay multiplier (typically 0.95)
        uint[] heap_;            // Binary heap of variable IDs
        uint[] heapIndex_;       // Position of each variable in heap
        uint heapSize_;
    }

    enum double RESCALE_LIMIT = 1e100;
    enum double INITIAL_ACTIVITY_INCR = 1.0;

    /**
     * Initialize for n variables.
     */
    void initialize(uint numVars, double decayFactor = 0.95) {
        activity_ = new double[](numVars + 1);
        activity_[] = 0.0;
        activityIncr_ = INITIAL_ACTIVITY_INCR;
        decayFactor_ = decayFactor;

        // Initialize heap with all variables
        heap_ = new uint[](numVars + 1);
        heapIndex_ = new uint[](numVars + 1);
        heapSize_ = numVars;

        foreach (i; 1 .. numVars + 1) {
            heap_[i - 1] = cast(uint)i;
            heapIndex_[i] = cast(uint)(i - 1);
        }
    }

    /**
     * Bump activity of a variable (call when it appears in learned clause).
     */
    void bumpActivity(Var v) {
        activity_[v.id] += activityIncr_;

        // Rescale if activities get too large
        if (activity_[v.id] > RESCALE_LIMIT) {
            rescaleActivities();
        }

        // Update heap position
        if (heapIndex_[v.id] < heapSize_) {
            siftUp(heapIndex_[v.id]);
        }
    }

    /**
     * Bump activity from a literal.
     */
    void bumpActivity(Literal lit) {
        bumpActivity(lit.var);
    }

    /**
     * Decay all activities (call after each conflict).
     */
    void decayActivities() {
        activityIncr_ /= decayFactor_;
    }

    /**
     * Get the activity of a variable.
     */
    double activity(Var v) const pure nothrow @nogc @safe {
        return activity_[v.id];
    }

    /**
     * Pick the unassigned variable with highest activity.
     *
     * Params:
     *   graph = Current assignment state
     *
     * Returns: Best variable to branch on, or Var.undefined if all assigned
     */
    Var pickBranchVariable(ref const ImplicationGraph graph) {
        while (heapSize_ > 0) {
            auto v = Var(heap_[0]);

            if (!graph.isAssigned(v)) {
                return v;
            }

            // Remove from heap and continue
            removeTop();
        }

        return Var.undefined;
    }

    /**
     * Re-insert a variable into the heap (call after backtracking).
     */
    void insert(Var v) {
        if (heapIndex_[v.id] < heapSize_) {
            // Already in heap
            return;
        }

        // Add at end and sift up
        auto pos = heapSize_;
        heapSize_++;
        heap_[pos] = v.id;
        heapIndex_[v.id] = pos;
        siftUp(pos);
    }

    /**
     * Re-insert all unassigned variables (call after backtracking).
     */
    void rebuildAfterBacktrack(ref const ImplicationGraph graph, uint numVars) {
        heapSize_ = 0;
        foreach (i; 1 .. numVars + 1) {
            if (!graph.isAssigned(Var(cast(uint)i))) {
                heap_[heapSize_] = cast(uint)i;
                heapIndex_[i] = heapSize_;
                heapSize_++;
            }
        }

        // Heapify
        if (heapSize_ > 1) {
            for (int i = cast(int)(heapSize_ / 2) - 1; i >= 0; i--) {
                siftDown(cast(uint)i);
            }
        }
    }

private:
    void rescaleActivities() {
        foreach (ref a; activity_) {
            a *= 1e-100;
        }
        activityIncr_ *= 1e-100;
    }

    void removeTop() {
        if (heapSize_ == 0) return;

        auto top = heap_[0];
        heapSize_--;

        if (heapSize_ > 0) {
            heap_[0] = heap_[heapSize_];
            heapIndex_[heap_[0]] = 0;
            siftDown(0);
        }

        heapIndex_[top] = uint.max;
    }

    void siftUp(uint pos) {
        auto v = heap_[pos];
        auto act = activity_[v];

        while (pos > 0) {
            auto parent = (pos - 1) / 2;
            auto pv = heap_[parent];

            if (activity_[pv] >= act) break;

            heap_[pos] = pv;
            heapIndex_[pv] = pos;
            pos = parent;
        }

        heap_[pos] = v;
        heapIndex_[v] = pos;
    }

    void siftDown(uint pos) {
        auto v = heap_[pos];
        auto act = activity_[v];

        while (true) {
            auto left = 2 * pos + 1;
            auto right = 2 * pos + 2;
            auto largest = pos;
            auto largestAct = act;

            if (left < heapSize_ && activity_[heap_[left]] > largestAct) {
                largest = left;
                largestAct = activity_[heap_[left]];
            }
            if (right < heapSize_ && activity_[heap_[right]] > largestAct) {
                largest = right;
            }

            if (largest == pos) break;

            heap_[pos] = heap_[largest];
            heapIndex_[heap_[pos]] = pos;
            pos = largest;
        }

        heap_[pos] = v;
        heapIndex_[v] = pos;
    }
}

/**
 * Phase saving: remember the last polarity of each variable.
 */
struct PhaseSaving {
    private {
        bool[] savedPhase_;  // true = prefer positive
    }

    void initialize(uint numVars) {
        savedPhase_ = new bool[](numVars + 1);
        savedPhase_[] = true;  // Default to positive
    }

    /**
     * Save the phase of a variable when it's assigned.
     */
    void savePhase(Var v, bool positive) {
        savedPhase_[v.id] = positive;
    }

    /**
     * Save phase from a literal.
     */
    void savePhase(Literal lit) {
        savedPhase_[lit.var.id] = lit.isPositive();
    }

    /**
     * Get the preferred polarity for a variable.
     */
    bool getPhase(Var v) const pure nothrow @nogc @safe {
        return savedPhase_[v.id];
    }

    /**
     * Create a literal with the saved phase.
     */
    Literal getLiteral(Var v) const pure nothrow @nogc @safe {
        return savedPhase_[v.id] ? v.pos() : v.neg();
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    VSIDS vsids;
    vsids.initialize(5);

    // Initially all activities are 0
    assert(vsids.activity(Var(1)) == 0.0);
    assert(vsids.activity(Var(5)) == 0.0);

    // Bump some variables
    vsids.bumpActivity(Var(3));
    vsids.bumpActivity(Var(3));
    vsids.bumpActivity(Var(1));

    assert(vsids.activity(Var(3)) > vsids.activity(Var(1)));
    assert(vsids.activity(Var(1)) > vsids.activity(Var(2)));

    // Pick should return var 3 (highest activity)
    ImplicationGraph g;
    g.initialize(5);
    auto pick = vsids.pickBranchVariable(g);
    assert(pick == Var(3));
}

unittest {
    // Phase saving
    PhaseSaving ps;
    ps.initialize(3);

    ps.savePhase(Var(1), false);
    ps.savePhase(Var(2), true);

    assert(ps.getPhase(Var(1)) == false);
    assert(ps.getPhase(Var(2)) == true);

    assert(ps.getLiteral(Var(1)) == Var(1).neg());
    assert(ps.getLiteral(Var(2)) == Var(2).pos());
}
