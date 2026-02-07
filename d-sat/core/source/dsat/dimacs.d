/**
 * DIMACS CNF Parser
 *
 * Parses the standard DIMACS CNF format used by SAT competitions.
 * This allows testing against standard benchmark suites.
 *
 * Format example:
 * ---
 * c This is a comment
 * p cnf 3 2
 * 1 -2 0
 * 2 3 -1 0
 * ---
 *
 * Where:
 * - 'c' lines are comments
 * - 'p cnf <vars> <clauses>' declares the problem
 * - Each clause is a space-separated list of literals ending with 0
 * - Positive integers are positive literals, negative are negated
 *
 * License: Boost Software License 1.0
 */
module dsat.dimacs;

import dsat.types;
import std.algorithm : splitter, map, filter;
import std.array : array;
import std.conv : to, ConvException;
import std.string : strip, startsWith;
import std.stdio : File;

/**
 * Result of parsing a DIMACS file.
 */
struct DimacsFormula {
    uint numVars;           /// Number of variables declared
    uint numClauses;        /// Number of clauses declared
    Literal[][] clauses;    /// The clauses

    /// Check if parsing was successful
    bool isValid() const pure nothrow @safe {
        return numVars > 0 && clauses.length > 0;
    }
}

/**
 * Parse DIMACS CNF from a string.
 */
DimacsFormula parseDimacs(string content) {
    DimacsFormula result;
    Literal[][] clauses;
    Literal[] currentClause;

    foreach (line; content.splitter('\n')) {
        line = line.strip();
        if (line.length == 0) continue;

        // Comment line
        if (line[0] == 'c') continue;

        // Problem line
        if (line.startsWith("p cnf")) {
            auto parts = line.splitter(' ').filter!(p => p.length > 0).array;
            if (parts.length >= 4) {
                try {
                    result.numVars = parts[2].to!uint;
                    result.numClauses = parts[3].to!uint;
                } catch (ConvException) {
                    // Invalid format
                }
            }
            continue;
        }

        // Clause line - parse integers
        foreach (token; line.splitter(' ').filter!(t => t.length > 0)) {
            int lit;
            try {
                lit = token.to!int;
            } catch (ConvException) {
                continue;  // Skip invalid tokens
            }

            if (lit == 0) {
                // End of clause
                if (currentClause.length > 0) {
                    clauses ~= currentClause.dup;
                    currentClause.length = 0;
                }
            } else {
                // Add literal to current clause
                uint varId = lit > 0 ? lit : -lit;
                bool neg = lit < 0;
                currentClause ~= Literal(Var(varId), neg);
            }
        }
    }

    // Handle case where last clause doesn't end with newline
    if (currentClause.length > 0) {
        clauses ~= currentClause;
    }

    result.clauses = clauses;
    return result;
}

/**
 * Parse DIMACS CNF from a file.
 */
DimacsFormula parseDimacsFile(string filename) {
    try {
        auto file = File(filename, "r");
        string content;
        foreach (line; file.byLine) {
            content ~= line ~ "\n";
        }
        return parseDimacs(content);
    } catch (Exception) {
        return DimacsFormula.init;
    }
}

/**
 * Convert a formula back to DIMACS format string.
 */
string toDimacs(uint numVars, const Literal[][] clauses) {
    import std.format : format;
    import std.array : Appender;

    Appender!string result;
    result ~= format("p cnf %d %d\n", numVars, clauses.length);

    foreach (clause; clauses) {
        foreach (lit; clause) {
            int val = lit.var.id;
            if (lit.isNegative) val = -val;
            result ~= format("%d ", val);
        }
        result ~= "0\n";
    }

    return result[];
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // Basic parsing test
    string dimacs = `
c Simple test
p cnf 3 2
1 -2 0
2 3 -1 0
`;
    auto formula = parseDimacs(dimacs);
    assert(formula.numVars == 3);
    assert(formula.numClauses == 2);
    assert(formula.clauses.length == 2);

    // First clause: x1 ∨ ¬x2
    assert(formula.clauses[0].length == 2);
    assert(formula.clauses[0][0] == Var(1).pos());
    assert(formula.clauses[0][1] == Var(2).neg());

    // Second clause: x2 ∨ x3 ∨ ¬x1
    assert(formula.clauses[1].length == 3);
    assert(formula.clauses[1][0] == Var(2).pos());
    assert(formula.clauses[1][1] == Var(3).pos());
    assert(formula.clauses[1][2] == Var(1).neg());
}

unittest {
    // Round-trip test
    Literal[][] clauses = [
        [Var(1).pos(), Var(2).neg()],
        [Var(2).pos(), Var(3).pos()],
    ];
    string dimacs = toDimacs(3, clauses);
    auto parsed = parseDimacs(dimacs);

    assert(parsed.numVars == 3);
    assert(parsed.clauses.length == 2);
    assert(parsed.clauses[0][0] == Var(1).pos());
}

unittest {
    // Empty/malformed input
    auto empty = parseDimacs("");
    assert(!empty.isValid());

    auto noHeader = parseDimacs("1 2 0\n");
    assert(noHeader.clauses.length == 1);  // Still parses clauses
}
