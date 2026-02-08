/**
    SAT-Based Dependency Resolution for DUB

    This module provides an alternative dependency resolver that uses
    SAT (Boolean Satisfiability) solving to find compatible package versions.

    Advantages over the default backtracking resolver:
    - Handles complex dependency graphs more efficiently
    - Provides definitive UNSAT when no solution exists
    - Can explain conflicts via learned clauses

    Copyright: © 2026
    License: Subject to the terms of the MIT license
*/
module dub.satresolver;

import dub.dependency;
import dub.internal.logging;
import dub.package_;
import dub.packagemanager;
import dub.packagesuppliers.packagesupplier : PackageSupplier;
import dub.project : SelectedVersions;

// Selective imports from d-sat to avoid collision with dub.dependency.Dependency
import dsat.types : Var, Literal, LBool, Result;
import dsat.solver : Solver;
import dsat.constraints : ConstraintBuilder, constraints;

import std.algorithm;
import std.array;
import std.conv : to;

/**
    SAT-based dependency resolver for DUB packages.

    Encodes the dependency resolution problem as a SAT formula and uses
    d-sat to find a satisfying assignment (valid version selection).
*/
class SATDependencyResolver {
private:
    PackageManager m_packageManager;
    PackageSupplier[] m_packageSuppliers;
    SelectedVersions m_selectedVersions;
    Package m_rootPackage;
    bool m_upgrade;
    bool m_preRelease;

    // SAT solver instance
    Solver m_solver;
    ConstraintBuilder m_constraints;

    // Variable mapping: PackageName -> Version[] -> Var
    Var[Version][PackageName] m_versionVars;

    // Reverse mapping for solution extraction
    struct VarInfo {
        PackageName name;
        Version ver;
    }
    VarInfo[uint] m_varInfo;

    // Cache for available versions
    Version[][PackageName] m_availableVersions;

    // Packages that have been processed
    bool[PackageName] m_processed;

public:
    /**
        Construct the SAT resolver.

        Params:
            packageManager = The package manager for loading packages
            packageSuppliers = Remote package registries
            rootPackage = The root package to resolve dependencies for
            selectedVersions = Currently selected versions (dub.selections.json)
            upgrade = Whether to upgrade existing selections
            preRelease = Whether to include pre-release versions
    */
    this(PackageManager packageManager,
         PackageSupplier[] packageSuppliers,
         Package rootPackage,
         SelectedVersions selectedVersions,
         bool upgrade = false,
         bool preRelease = false)
    {
        m_packageManager = packageManager;
        m_packageSuppliers = packageSuppliers;
        m_rootPackage = rootPackage;
        m_selectedVersions = selectedVersions;
        m_upgrade = upgrade;
        m_preRelease = preRelease;

        m_solver = new Solver();
        m_constraints = constraints(m_solver);
    }

    /**
        Resolve dependencies using SAT solving.

        Returns:
            A map of package names to selected versions, or null if unsatisfiable.
    */
    Dependency[PackageName] resolve() {
        logDiagnostic("SAT resolver: starting resolution for %s", m_rootPackage.name);

        // Phase 1: Collect all reachable packages and their versions
        collectPackages(PackageName(m_rootPackage.name), Dependency(m_rootPackage.version_));

        // Phase 2: Create SAT variables and constraints
        createVariables();
        addAtMostOneConstraints();
        addRootConstraint();
        addDependencyConstraints();

        // Phase 3: Solve
        logDiagnostic("SAT resolver: %d variables, %d clauses",
            m_solver.numVars, m_solver.numClauses);

        auto result = m_solver.solve();

        if (result != Result.sat) {
            logError("SAT resolver: no solution found (UNSAT)");
            return null;
        }

        // Phase 4: Extract solution
        return extractSolution();
    }

private:
    /**
        Recursively collect all reachable packages and their available versions.
    */
    void collectPackages(PackageName name, Dependency constraint) {
        auto baseName = name.main;

        if (baseName in m_processed) return;
        m_processed[baseName] = true;

        // Get available versions
        Version[] versions = getAvailableVersions(baseName);
        if (versions.length == 0) {
            logWarn("SAT resolver: no versions found for %s", baseName);
            return;
        }

        m_availableVersions[baseName] = versions;

        // Recursively process dependencies of each version
        foreach (ver; versions) {
            auto pkg = getPackage(baseName, ver);
            if (pkg is null) continue;

            foreach (dep; pkg.getAllDependenciesRange()) {
                collectPackages(dep.name.main, dep.spec);
            }
        }
    }

    /**
        Get available versions for a package from local cache and registries.
    */
    Version[] getAvailableVersions(PackageName name) {
        Version[] versions;

        // Check local packages
        foreach (p; m_packageManager.getPackageIterator(name.toString())) {
            versions ~= p.version_;
        }

        // Check registries
        foreach (ps; m_packageSuppliers) {
            try {
                auto remoteVersions = ps.getVersions(name);
                foreach (v; remoteVersions) {
                    if (!m_preRelease && v.isPreRelease) continue;
                    if (!versions.canFind(v)) {
                        versions ~= v;
                    }
                }
            } catch (Exception e) {
                logDebug("Error fetching versions for %s: %s", name, e.msg);
            }
        }

        // Sort descending (prefer newer versions)
        versions.sort!((a, b) => a > b);

        return versions;
    }

    /**
        Get a package by name and version.
    */
    Package getPackage(PackageName name, Version ver) {
        // Try local first
        auto pkg = m_packageManager.getPackage(name, ver);
        if (pkg !is null) return pkg;

        // TODO: Enable once API is adapted for VersionRange
        version (none) {
            // Try to fetch from registries
            foreach (ps; m_packageSuppliers) {
                try {
                    auto recipe = ps.fetchPackageRecipe(name, Dependency(ver), false);
                    if (!recipe.isNull) {
                        // Create a temporary package from recipe
                        // This is simplified - in reality we'd need to handle this better
                        return null; // For now, skip remote-only packages
                    }
                } catch (Exception e) {
                    logDebug("Error fetching %s %s: %s", name, ver, e.msg);
                }
            }
        }

        return null;
    }

    /**
        Create SAT variables for each (package, version) pair.
    */
    void createVariables() {
        foreach (name, versions; m_availableVersions) {
            foreach (ver; versions) {
                auto v = m_solver.newVar();
                m_versionVars[name][ver] = v;
                m_varInfo[v.id] = VarInfo(name, ver);
            }
        }
    }

    /**
        Add at-most-one constraint for each package.
        Only one version of each package can be selected.
    */
    void addAtMostOneConstraints() {
        foreach (name, versionVars; m_versionVars) {
            if (versionVars.length <= 1) continue;

            Literal[] lits;
            foreach (ver, v; versionVars) {
                lits ~= v.pos();
            }
            m_constraints.addAtMostOne(lits);
        }
    }

    /**
        Add constraint that root package must be selected.
    */
    void addRootConstraint() {
        auto rootName = PackageName(m_rootPackage.name).main;
        if (rootName !in m_versionVars) return;

        auto rootVersion = m_rootPackage.version_;
        if (rootVersion in m_versionVars[rootName]) {
            // Root package version is fixed
            m_solver.addClause([m_versionVars[rootName][rootVersion].pos()]);
        }
    }

    /**
        Add dependency implication constraints.
        If package@version is selected, its dependencies must be satisfiable.
    */
    void addDependencyConstraints() {
        foreach (name, versions; m_availableVersions) {
            foreach (ver; versions) {
                if (ver !in m_versionVars[name]) continue;
                auto pkgVar = m_versionVars[name][ver];

                auto pkg = getPackage(name, ver);
                if (pkg is null) {
                    // Can't load package - make this version unusable
                    m_solver.addClause([pkgVar.neg()]);
                    continue;
                }

                foreach (dep; pkg.getAllDependenciesRange()) {
                    addDependencyImplication(pkgVar, dep.name.main, dep.spec);
                }
            }
        }
    }

    /**
        Add implication: if pkgVar is true, at least one matching dep version must be true.
    */
    void addDependencyImplication(Var pkgVar, PackageName depName, Dependency constraint) {
        if (depName !in m_versionVars) {
            // Dependency not available - this version is unusable
            m_solver.addClause([pkgVar.neg()]);
            return;
        }

        Literal[] matchingLits;
        foreach (ver, depVar; m_versionVars[depName]) {
            if (constraint.matches(ver)) {
                matchingLits ~= depVar.pos();
            }
        }

        if (matchingLits.length == 0) {
            // No matching version - unusable
            m_solver.addClause([pkgVar.neg()]);
        } else {
            // pkgVar → (dep1 ∨ dep2 ∨ ...)
            m_solver.addClause([pkgVar.neg()] ~ matchingLits);
        }
    }

    /**
        Extract the solution from the SAT solver.
    */
    Dependency[PackageName] extractSolution() {
        Dependency[PackageName] result;

        foreach (name, versionVars; m_versionVars) {
            foreach (ver, v; versionVars) {
                if (m_solver.value(v) == LBool.ltrue) {
                    result[name] = Dependency(ver);
                    logDiagnostic("SAT resolver: selected %s %s", name, ver);
                    break;
                }
            }
        }

        return result;
    }
}
