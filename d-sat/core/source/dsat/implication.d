/**
 * Implication Graph for Conflict Analysis
 *
 * This module tracks the "reason" for each variable assignment,
 * enabling conflict-driven clause learning (CDNL).
 *
 * License: Boost Software License 1.0
 */
module dsat.implication;

import dsat.types;
import std.algorithm : canFind, count, filter, map, sort;
import std.array : array, Appender;

/**
 * Reason why a literal was assigned.
 */
struct Reason {
    enum Type : ubyte {
        decision,    // Variable was picked as a decision
        unit,        // Initial unit clause propagation
        propagation, // Propagated from a clause
    }

    Type type;
    uint clauseIdx = uint.max;

    static Reason decision() pure nothrow @nogc @safe {
        return Reason(Type.decision);
    }

    static Reason unit() pure nothrow @nogc @safe {
        return Reason(Type.unit);
    }

    static Reason propagation(uint clauseIdx) pure nothrow @nogc @safe {
        return Reason(Type.propagation, clauseIdx);
    }

    bool isDecision() const pure nothrow @nogc @safe {
        return type == Type.decision;
    }
}

/**
 * Extended trail that tracks reasons for assignments.
 */
struct ImplicationGraph {
    private {
        Reason[] reasons_;
        uint[] levels_;
        Literal[] trail_;
        uint[] trailLim_;
        LBool[] values_;
        uint numVars_;
    }

    void initialize(uint numVars) {
        numVars_ = numVars;
        values_ = new LBool[](numVars + 1);
        reasons_ = new Reason[](numVars + 1);
        levels_ = new uint[](numVars + 1);
        values_[] = LBool.undef;
        trail_.length = 0;
        trailLim_.length = 0;
    }

    uint decisionLevel() const pure nothrow @nogc @safe {
        return cast(uint)trailLim_.length;
    }

    LBool value(Var v) const pure nothrow @nogc @safe {
        return values_[v.id];
    }

    LBool value(Literal lit) const pure nothrow @nogc @safe {
        auto v = values_[lit.var.id];
        return lit.isNegative ? negate(v) : v;
    }

    uint level(Var v) const pure nothrow @nogc @safe {
        return levels_[v.id];
    }

    Reason reason(Var v) const pure nothrow @nogc @safe {
        return reasons_[v.id];
    }

    const(Literal)[] trail() const pure nothrow @nogc @safe {
        return trail_;
    }

    size_t numAssigned() const pure nothrow @nogc @safe {
        return trail_.length;
    }

    void newDecisionLevel() {
        trailLim_ ~= cast(uint)trail_.length;
    }

    bool enqueue(Literal lit, Reason reason) {
        auto v = lit.var;
        auto current = values_[v.id];

        if (current != LBool.undef) {
            auto expected = lit.isNegative ? LBool.lfalse : LBool.ltrue;
            return current == expected;
        }

        values_[v.id] = lit.isNegative ? LBool.lfalse : LBool.ltrue;
        levels_[v.id] = decisionLevel();
        reasons_[v.id] = reason;
        trail_ ~= lit;
        return true;
    }

    bool decide(Literal lit) {
        return enqueue(lit, Reason.decision());
    }

    void backtrackTo(uint level) {
        if (level >= decisionLevel()) return;

        // Unassign everything above the target level
        auto cutoff = trailLim_[level];
        while (trail_.length > cutoff) {
            auto lit = trail_[$ - 1];
            values_[lit.var.id] = LBool.undef;
            trail_ = trail_[0 .. $ - 1];
        }

        trailLim_ = trailLim_[0 .. level];
    }

    void reset() {
        values_[] = LBool.undef;
        trail_.length = 0;
        trailLim_.length = 0;
    }

    Var findUnassigned() const pure nothrow @nogc @safe {
        foreach (i; 1 .. numVars_ + 1) {
            if (values_[i] == LBool.undef)
                return Var(cast(uint)i);
        }
        return Var.undefined;
    }

    bool isAssigned(Var v) const pure nothrow @nogc @safe {
        return values_[v.id] != LBool.undef;
    }
}

/**
 * Result of conflict analysis.
 */
struct ConflictAnalysisResult {
    Literal[] learnedClause;
    uint backtrackLevel;
    bool valid;
}

/**
 * Analyze a conflict and produce a learned clause using 1-UIP scheme.
 */
ConflictAnalysisResult analyzeConflict(
    ref const ImplicationGraph graph,
    const Literal[] conflictClause,
    const Literal[][] clauses
) {
    ConflictAnalysisResult result;

    if (graph.decisionLevel() == 0) {
        result.valid = true;
        result.backtrackLevel = 0;
        return result;
    }

    bool[uint] seen;
    Appender!(Literal[]) learned;
    uint currentLevelCount = 0;
    uint currentLevel = graph.decisionLevel();

    foreach (lit; conflictClause) {
        auto v = lit.var;
        if (v.id in seen) continue;
        seen[v.id] = true;

        if (graph.level(v) == currentLevel) {
            currentLevelCount++;
        } else if (graph.level(v) > 0) {
            learned ~= ~lit;
        }
    }

    auto trail = graph.trail();
    size_t trailIdx = trail.length;

    while (currentLevelCount > 1 && trailIdx > 0) {
        trailIdx--;
        auto lit = trail[trailIdx];
        auto v = lit.var;

        if (!(v.id in seen)) continue;
        seen.remove(v.id);

        auto reason = graph.reason(v);
        if (reason.type != Reason.Type.propagation) {
            if (graph.level(v) == currentLevel) {
                currentLevelCount--;
            }
            continue;
        }

        if (reason.clauseIdx >= clauses.length) continue;
        auto reasonClause = clauses[reason.clauseIdx];

        foreach (rlit; reasonClause) {
            auto rv = rlit.var;
            if (rv == v) continue;
            if (rv.id in seen) continue;
            seen[rv.id] = true;

            if (graph.level(rv) == currentLevel) {
                currentLevelCount++;
            } else if (graph.level(rv) > 0) {
                learned ~= ~rlit;
            }
        }

        if (graph.level(v) == currentLevel) {
            currentLevelCount--;
        }
    }

    // Find the UIP
    while (trailIdx > 0) {
        trailIdx--;
        auto lit = trail[trailIdx];
        if (lit.var.id in seen && graph.level(lit.var) == currentLevel) {
            learned ~= ~lit;
            break;
        }
    }

    uint backLevel = 0;
    auto learnedData = learned[];
    foreach (lit; learnedData) {
        auto lvl = graph.level(lit.var);
        if (lvl != currentLevel && lvl > backLevel) {
            backLevel = lvl;
        }
    }

    if (learnedData.length > 0) {
        foreach (i, lit; learnedData) {
            if (graph.level(lit.var) == currentLevel) {
                auto tmp = learnedData[0];
                learnedData[0] = lit;
                learnedData[i] = tmp;
                break;
            }
        }
    }

    result.learnedClause = learnedData.dup;
    result.backtrackLevel = backLevel;
    result.valid = true;
    return result;
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    ImplicationGraph g;
    g.initialize(5);

    assert(g.decisionLevel() == 0);
    assert(g.value(Var(1)) == LBool.undef);

    // Make a decision at level 1
    g.newDecisionLevel();
    assert(g.decisionLevel() == 1);
    assert(g.decide(Var(1).pos()));
    assert(g.value(Var(1)) == LBool.ltrue);
    assert(g.level(Var(1)) == 1);
    assert(g.reason(Var(1)).isDecision());

    // Propagate at level 1
    assert(g.enqueue(Var(2).neg(), Reason.propagation(0)));
    assert(g.value(Var(2)) == LBool.lfalse);
    assert(g.level(Var(2)) == 1);

    // Backtrack to level 0
    g.backtrackTo(0);
    assert(g.decisionLevel() == 0);
    assert(g.value(Var(1)) == LBool.undef);
    assert(g.value(Var(2)) == LBool.undef);
}

unittest {
    ImplicationGraph g;
    g.initialize(3);

    g.newDecisionLevel();
    g.decide(Var(1).pos());

    // Try conflicting assignment
    assert(!g.enqueue(Var(1).neg(), Reason.propagation(0)));
}
