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
 * solver.addClause([x.pos(), y.pos()]);
 * solver.addClause([x.neg(), z.pos()]);
 * solver.addClause([y.neg(), z.neg()]);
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
public import dsat.implication;
