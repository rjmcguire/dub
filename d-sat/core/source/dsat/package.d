/**
 * D-SAT: A Production-Quality CDNL SAT Solver
 *
 * This module provides the public API for the SAT solver.
 *
 * Example:
 * ---
 * auto solver = new Solver();
 * 
 * auto x = solver.newVar();
 * auto y = solver.newVar();
 * auto z = solver.newVar();
 * 
 * // (x ∨ y) ∧ (¬x ∨ z) ∧ (¬y ∨ ¬z)
 * solver.addClause([x, y]);
 * solver.addClause([~x, z]);
 * solver.addClause([~y, ~z]);
 * 
 * if (solver.solve() == Result.sat) {
 *     writeln("SAT: x=", solver.value(x));
 * }
 * ---
 *
 * License: Boost Software License 1.0
 */
module dsat;

public import dsat.types;
public import dsat.solver;
public import dsat.dimacs;
