/**
 * Variable Assignment Tracking
 *
 * This module manages the current assignment of truth values to variables,
 * along with the trail (history) of assignments and decision levels.
 *
 * License: Boost Software License 1.0
 */
module dsat.assignment;

import dsat.types;
import std.array : Appender;

/**
 * Tracks the current partial assignment and decision trail.
 *
 * The trail is a stack of assignments in chronological order.
 * Each decision level marks a point where we made a choice (rather than
 * being forced by unit propagation).
 */
struct Assignment {
    private {
        LBool[] values_;           // Current value of each variable
        uint[] levels_;            // Decision level at which each var was assigned
        Literal[] trail_;          // Stack of assigned literals in order
        uint[] levelStarts_;       // Index into trail where each level begins
        uint currentLevel_;        // Current decision level
    }

    /**
     * Initialize assignment tracking for n variables.
     * Variable IDs are 1-indexed, so we allocate n+1 slots.
     */
    void initialize(uint numVars) {
        values_ = new LBool[](numVars + 1);
        levels_ = new uint[](numVars + 1);
        values_[] = LBool.undef;
        levels_[] = 0;
        trail_.length = 0;
        levelStarts_ = [0];
        currentLevel_ = 0;
    }

    /// Get the current value of a variable
    LBool value(Var v) const pure nothrow @nogc @safe {
        if (v.id >= values_.length) return LBool.undef;
        return values_[v.id];
    }

    /// Get the current value of a literal
    LBool value(Literal lit) const pure nothrow @nogc @safe {
        auto v = value(lit.var);
        return lit.isNegative ? negate(v) : v;
    }

    /// Check if a variable is assigned
    bool isAssigned(Var v) const pure nothrow @nogc @safe {
        return value(v) != LBool.undef;
    }

    /// Check if a literal is satisfied under current assignment
    bool isSatisfied(Literal lit) const pure nothrow @nogc @safe {
        return value(lit) == LBool.ltrue;
    }

    /// Check if a literal is falsified under current assignment
    bool isFalsified(Literal lit) const pure nothrow @nogc @safe {
        return value(lit) == LBool.lfalse;
    }

    /// Get the decision level at which a variable was assigned
    uint level(Var v) const pure nothrow @nogc @safe {
        if (v.id >= levels_.length) return 0;
        return levels_[v.id];
    }

    /// Current decision level
    uint decisionLevel() const pure nothrow @nogc @safe {
        return currentLevel_;
    }

    /// Number of assigned variables
    size_t numAssigned() const pure nothrow @nogc @safe {
        return trail_.length;
    }

    /// The trail of assignments
    const(Literal)[] trail() const pure nothrow @nogc @safe {
        return trail_;
    }

    /**
     * Start a new decision level.
     * Call this before making a decision (non-forced assignment).
     */
    void newDecisionLevel() {
        currentLevel_++;
        levelStarts_ ~= cast(uint)trail_.length;
    }

    /**
     * Assign a literal at the current decision level.
     * Returns false if the assignment conflicts with current state.
     */
    bool assign(Literal lit) {
        auto v = lit.var;
        auto currentVal = values_[v.id];

        if (currentVal != LBool.undef) {
            // Already assigned - check for conflict
            auto newVal = lit.isNegative ? LBool.lfalse : LBool.ltrue;
            return currentVal == newVal;
        }

        // Make the assignment
        values_[v.id] = lit.isNegative ? LBool.lfalse : LBool.ltrue;
        levels_[v.id] = currentLevel_;
        trail_ ~= lit;
        return true;
    }

    /**
     * Backtrack to a given decision level.
     * Unassigns all variables assigned at levels > targetLevel.
     */
    void backtrackTo(uint targetLevel) {
        if (targetLevel >= currentLevel_) return;

        // Find where to cut the trail
        auto cutPoint = levelStarts_[targetLevel + 1];

        // Unassign everything after the cut point
        foreach (lit; trail_[cutPoint .. $]) {
            values_[lit.var.id] = LBool.undef;
        }

        // Truncate trail and level starts
        trail_ = trail_[0 .. cutPoint];
        levelStarts_ = levelStarts_[0 .. targetLevel + 2];
        currentLevel_ = targetLevel;
    }

    /**
     * Reset to initial state (decision level 0, no assignments).
     */
    void reset() {
        values_[] = LBool.undef;
        levels_[] = 0;
        trail_.length = 0;
        levelStarts_ = [0];
        currentLevel_ = 0;
    }

    /**
     * Find the first unassigned variable (for naive variable selection).
     */
    Var findUnassigned() const pure nothrow @nogc @safe {
        foreach (i; 1 .. values_.length) {
            if (values_[i] == LBool.undef)
                return Var(cast(uint)i);
        }
        return Var.undefined;
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    Assignment a;
    a.initialize(5);

    // Initially all unassigned
    assert(a.value(Var(1)) == LBool.undef);
    assert(a.value(Var(5)) == LBool.undef);
    assert(a.decisionLevel == 0);

    // Assign x1 = true at level 0
    assert(a.assign(Var(1).pos()));
    assert(a.value(Var(1)) == LBool.ltrue);
    assert(a.isSatisfied(Var(1).pos()));
    assert(a.isFalsified(Var(1).neg()));

    // Start new decision level and assign x2 = false
    a.newDecisionLevel();
    assert(a.decisionLevel == 1);
    assert(a.assign(Var(2).neg()));
    assert(a.value(Var(2)) == LBool.lfalse);
    assert(a.level(Var(2)) == 1);

    // Assign x3 = true at same level
    assert(a.assign(Var(3).pos()));
    assert(a.level(Var(3)) == 1);

    // Backtrack to level 0
    a.backtrackTo(0);
    assert(a.decisionLevel == 0);
    assert(a.value(Var(1)) == LBool.ltrue);  // Still assigned
    assert(a.value(Var(2)) == LBool.undef);  // Unassigned
    assert(a.value(Var(3)) == LBool.undef);  // Unassigned
}

unittest {
    Assignment a;
    a.initialize(3);

    // Conflicting assignment should return false
    a.assign(Var(1).pos());
    assert(!a.assign(Var(1).neg()));  // Conflict!

    // Same assignment should return true
    assert(a.assign(Var(1).pos()));
}
