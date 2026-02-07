/**
 * Core Types for D-SAT
 *
 * This module defines the fundamental data structures used throughout
 * the SAT solver: variables, literals, clauses, and assignments.
 *
 * Design principles:
 * - Value types where possible for cache efficiency
 * - `@nogc` and `nothrow` for hot paths
 * - Clear distinction between internal and external variable IDs
 *
 * License: Boost Software License 1.0
 */
module dsat.types;

import std.traits : isIntegral;

/**
 * A boolean variable in the SAT problem.
 *
 * Variables are represented as unsigned integers internally.
 * Variable 0 is reserved as an invalid/null sentinel.
 */
struct Var {
    private uint id_ = 0;

    /// Construct a variable from its internal ID
    this(uint id) pure nothrow @nogc @safe {
        this.id_ = id;
    }

    /// Returns the internal ID of this variable
    uint id() const pure nothrow @nogc @safe {
        return id_;
    }

    /// Check if this is a valid (non-null) variable
    bool isValid() const pure nothrow @nogc @safe {
        return id_ != 0;
    }

    /// Create a positive literal from this variable
    Literal pos() const pure nothrow @nogc @safe {
        return Literal(this, false);
    }

    /// Create a negative literal from this variable
    Literal neg() const pure nothrow @nogc @safe {
        return Literal(this, true);
    }

    /// Null/invalid variable sentinel
    enum Var undefined = Var(0);

    /// Support `~var` as shorthand for `var.neg()`
    Literal opUnary(string op : "~")() const pure nothrow @nogc @safe {
        return neg();
    }

    /// Implicit conversion to positive literal
    alias opCast(T : Literal) = pos;

    int opCmp(const Var other) const pure nothrow @nogc @safe {
        return (id_ > other.id_) - (id_ < other.id_);
    }

    bool opEquals(const Var other) const pure nothrow @nogc @safe {
        return id_ == other.id_;
    }

    size_t toHash() const pure nothrow @nogc @safe {
        return id_;
    }
}

/**
 * A literal is a variable or its negation.
 *
 * Internally represented as a single uint using the standard encoding:
 *   lit = 2 * var + sign
 * where sign is 1 for negative literals, 0 for positive.
 *
 * This encoding allows efficient negation via XOR with 1.
 */
struct Literal {
    private uint code_ = 0;

    /// Construct from variable and sign
    this(Var v, bool negative) pure nothrow @nogc @safe {
        code_ = (v.id << 1) | (negative ? 1 : 0);
    }

    /// Construct from raw encoding
    private this(uint code) pure nothrow @nogc @safe {
        code_ = code;
    }

    /// Get the underlying variable
    Var var() const pure nothrow @nogc @safe {
        return Var(code_ >> 1);
    }

    /// Returns true if this is a negated literal
    bool isNegative() const pure nothrow @nogc @safe {
        return (code_ & 1) != 0;
    }

    /// Returns true if this is a positive literal
    bool isPositive() const pure nothrow @nogc @safe {
        return (code_ & 1) == 0;
    }

    /// Returns the negation of this literal
    Literal negated() const pure nothrow @nogc @safe {
        return Literal(code_ ^ 1);
    }

    /// Support `~lit` for negation
    Literal opUnary(string op : "~")() const pure nothrow @nogc @safe {
        return negated();
    }

    /// Get the raw encoding (useful for array indexing)
    uint toIndex() const pure nothrow @nogc @safe {
        return code_;
    }

    /// Create literal from raw encoding
    static Literal fromIndex(uint idx) pure nothrow @nogc @safe {
        return Literal(idx);
    }

    /// Undefined/null literal sentinel
    enum Literal undefined = Literal(0);

    /// Check if this is a valid literal
    bool isValid() const pure nothrow @nogc @safe {
        return var.isValid();
    }

    int opCmp(const Literal other) const pure nothrow @nogc @safe {
        return (code_ > other.code_) - (code_ < other.code_);
    }

    bool opEquals(const Literal other) const pure nothrow @nogc @safe {
        return code_ == other.code_;
    }

    size_t toHash() const pure nothrow @nogc @safe {
        return code_;
    }

    /// String representation for debugging
    string toString() const pure @safe {
        import std.conv : to;
        if (!isValid()) return "?";
        return (isNegative() ? "~" : "") ~ "x" ~ var.id.to!string;
    }
}

/**
 * Truth value for a variable or literal.
 */
enum LBool : byte {
    lfalse = -1,  /// Known to be false
    undef = 0,    /// Unknown/unassigned
    ltrue = 1     /// Known to be true
}

/// Negate a truth value
LBool negate(LBool v) pure nothrow @nogc @safe {
    return cast(LBool)(-cast(byte)v);
}

/// Convert bool to LBool
LBool toLBool(bool b) pure nothrow @nogc @safe {
    return b ? LBool.ltrue : LBool.lfalse;
}

/**
 * A clause is a disjunction of literals.
 *
 * Clauses are stored as slices into a clause database. This struct
 * provides a view into a clause without owning the memory.
 */
struct ClauseRef {
    private Literal[] literals_;
    private uint activity_;      // For clause deletion heuristics
    private bool learned_;       // Was this clause learned during search?

    /// Construct a clause reference from a literal array
    this(Literal[] lits, bool learned = false) pure nothrow @nogc @safe {
        literals_ = lits;
        learned_ = learned;
        activity_ = 0;
    }

    /// Get the literals in this clause
    Literal[] literals() pure nothrow @nogc @safe {
        return literals_;
    }

    /// Get the literals (const)
    const(Literal)[] literals() const pure nothrow @nogc @safe {
        return literals_;
    }

    /// Number of literals
    size_t length() const pure nothrow @nogc @safe {
        return literals_.length;
    }

    /// Is this an empty clause (always false)?
    bool isEmpty() const pure nothrow @nogc @safe {
        return literals_.length == 0;
    }

    /// Is this a unit clause (single literal)?
    bool isUnit() const pure nothrow @nogc @safe {
        return literals_.length == 1;
    }

    /// Is this a binary clause?
    bool isBinary() const pure nothrow @nogc @safe {
        return literals_.length == 2;
    }

    /// Was this clause learned during search?
    bool isLearned() const pure nothrow @nogc @safe {
        return learned_;
    }

    /// Index into literals
    Literal opIndex(size_t i) const pure nothrow @nogc @safe {
        return literals_[i];
    }

    /// Iterate over literals
    int opApply(scope int delegate(Literal) dg) {
        foreach (lit; literals_) {
            if (auto r = dg(lit))
                return r;
        }
        return 0;
    }

    /// Iterate with index
    int opApply(scope int delegate(size_t, Literal) dg) {
        foreach (i, lit; literals_) {
            if (auto r = dg(i, lit))
                return r;
        }
        return 0;
    }
}

/**
 * Result of a SAT solver run.
 */
enum Result {
    sat,        /// Satisfiable - a model was found
    unsat,      /// Unsatisfiable - no model exists
    unknown     /// Unknown - solver was interrupted or hit limits
}

/**
 * Statistics collected during solving.
 */
struct SolverStats {
    ulong decisions;        /// Number of decision variables picked
    ulong propagations;     /// Number of unit propagations
    ulong conflicts;        /// Number of conflicts encountered
    ulong learnedClauses;   /// Number of clauses learned
    ulong restarts;         /// Number of restarts performed
    ulong deletedClauses;   /// Number of learned clauses deleted

    /// Reset all statistics to zero
    void reset() pure nothrow @nogc @safe {
        this = SolverStats.init;
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // Variable tests
    auto v1 = Var(1);
    auto v2 = Var(2);
    assert(v1.isValid());
    assert(v1 != v2);
    assert(Var.undefined.isValid() == false);

    // Literal tests
    auto pos = v1.pos();
    auto neg = v1.neg();
    assert(pos.var == v1);
    assert(neg.var == v1);
    assert(pos.isPositive());
    assert(neg.isNegative());
    assert(~pos == neg);
    assert(~neg == pos);
    assert(pos.negated() == neg);

    // Literal encoding
    assert(pos.toIndex() == 2);  // var 1, positive = 2*1 + 0
    assert(neg.toIndex() == 3);  // var 1, negative = 2*1 + 1

    // LBool tests
    assert(negate(LBool.ltrue) == LBool.lfalse);
    assert(negate(LBool.lfalse) == LBool.ltrue);
    assert(negate(LBool.undef) == LBool.undef);
    assert(toLBool(true) == LBool.ltrue);
    assert(toLBool(false) == LBool.lfalse);
}

unittest {
    // ClauseRef tests
    Literal[] lits = [Var(1).pos(), Var(2).neg(), Var(3).pos()];
    auto clause = ClauseRef(lits);

    assert(clause.length == 3);
    assert(!clause.isEmpty());
    assert(!clause.isUnit());
    assert(!clause.isBinary());
    assert(clause[0] == Var(1).pos());
    assert(clause[1] == Var(2).neg());

    // Iteration
    size_t count = 0;
    foreach (lit; clause) {
        count++;
    }
    assert(count == 3);
}

unittest {
    // Literal string representation
    auto lit = Var(5).pos();
    assert(lit.toString() == "x5");
    assert((~lit).toString() == "~x5");
}
