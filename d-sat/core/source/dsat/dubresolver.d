/**
 * DUB Dependency Resolution via SAT Solver
 *
 * This module demonstrates how to encode DUB dependency constraints
 * as SAT problems and solve them with d-sat.
 *
 * The encoding:
 * - Each (package, version) pair gets a variable
 * - At-most-one constraint: can only select one version per package
 * - At-least-one constraint: required packages must have a version selected
 * - Dependency constraints: if package@v selected, deps must be satisfiable
 *
 * License: Boost Software License 1.0
 */
module dsat.dubresolver;

import dsat.types;
import dsat.solver;
import dsat.constraints;

import std.algorithm : map, filter, each, canFind;
import std.array : array, Appender;
import std.conv : to;

/**
 * Semantic version for packages.
 */
struct SemVer {
    uint major, minor, patch;

    this(uint major, uint minor = 0, uint patch = 0) {
        this.major = major;
        this.minor = minor;
        this.patch = patch;
    }

    int opCmp(const SemVer other) const {
        if (major != other.major) return major < other.major ? -1 : 1;
        if (minor != other.minor) return minor < other.minor ? -1 : 1;
        if (patch != other.patch) return patch < other.patch ? -1 : 1;
        return 0;
    }

    bool opEquals(const SemVer other) const {
        return major == other.major && minor == other.minor && patch == other.patch;
    }

    string toString() const {
        return major.to!string ~ "." ~ minor.to!string ~ "." ~ patch.to!string;
    }

    static SemVer parse(string s) {
        import std.string : split;
        auto parts = s.split(".");
        return SemVer(
            parts.length > 0 ? parts[0].to!uint : 0,
            parts.length > 1 ? parts[1].to!uint : 0,
            parts.length > 2 ? parts[2].to!uint : 0
        );
    }
}

/**
 * Version constraint (simplified).
 */
struct VersionRange {
    enum Type { any, exact, gte, lt, range }
    Type type;
    SemVer min, max;

    static VersionRange any() {
        return VersionRange(Type.any);
    }

    static VersionRange exact(SemVer v) {
        return VersionRange(Type.exact, v, v);
    }

    static VersionRange gte(SemVer v) {
        return VersionRange(Type.gte, v);
    }

    static VersionRange lt(SemVer v) {
        return VersionRange(Type.lt, SemVer.init, v);
    }

    static VersionRange range(SemVer min, SemVer max) {
        return VersionRange(Type.range, min, max);
    }

    bool matches(SemVer v) const {
        final switch (type) {
            case Type.any: return true;
            case Type.exact: return v == min;
            case Type.gte: return v >= min;
            case Type.lt: return v < max;
            case Type.range: return v >= min && v < max;
        }
    }
}

/**
 * A package dependency.
 */
struct Dependency {
    string name;
    VersionRange constraint;
}

/**
 * A package version with its dependencies.
 */
struct PackageVersion {
    string name;
    SemVer version_;
    Dependency[] dependencies;
}

/**
 * SAT-based dependency resolver.
 */
class SATResolver {
    private {
        Solver solver_;
        ConstraintBuilder cb_;

        // Package registry: name -> available versions
        PackageVersion[][string] registry_;

        // Variable mapping: (name, version) -> Var
        Var[string] varMap_;
        string[uint] reverseMap_;  // var.id -> "name@version"
    }

    this() {
        solver_ = new Solver();
        cb_ = constraints(solver_);
    }

    /**
     * Register available package versions.
     */
    void addPackage(PackageVersion pkg) {
        registry_[pkg.name] ~= pkg;
    }

    /**
     * Resolve dependencies starting from root packages.
     *
     * Returns: Selected versions, or null if unsatisfiable
     */
    string[string] resolve(string[] rootPackages) {
        // Create variables for all package versions
        createVariables();

        // Add constraints
        addAtMostOnePerPackage();
        addRootRequirements(rootPackages);
        addDependencyImplications();

        // Solve
        if (solver_.solve() != Result.sat) {
            return null;
        }

        // Extract solution
        string[string] result;
        foreach (name, versions; registry_) {
            foreach (pv; versions) {
                auto key = name ~ "@" ~ pv.version_.toString();
                if (key in varMap_) {
                    auto v = varMap_[key];
                    if (solver_.value(v) == LBool.ltrue) {
                        result[name] = pv.version_.toString();
                        break;
                    }
                }
            }
        }
        return result;
    }

    /**
     * Get solver statistics.
     */
    SolverStats stats() const {
        return solver_.stats();
    }

private:
    void createVariables() {
        foreach (name, versions; registry_) {
            foreach (pv; versions) {
                auto key = name ~ "@" ~ pv.version_.toString();
                auto v = solver_.newVar();
                varMap_[key] = v;
                reverseMap_[v.id] = key;
            }
        }
    }

    void addAtMostOnePerPackage() {
        foreach (name, versions; registry_) {
            if (versions.length <= 1) continue;

            Literal[] lits;
            foreach (pv; versions) {
                auto key = name ~ "@" ~ pv.version_.toString();
                lits ~= varMap_[key].pos();
            }
            cb_.addAtMostOne(lits);
        }
    }

    void addRootRequirements(string[] roots) {
        foreach (root; roots) {
            if (root !in registry_) continue;

            Literal[] lits;
            foreach (pv; registry_[root]) {
                auto key = root ~ "@" ~ pv.version_.toString();
                lits ~= varMap_[key].pos();
            }

            // At least one version must be selected
            solver_.addClause(lits);
        }
    }

    void addDependencyImplications() {
        foreach (name, versions; registry_) {
            foreach (pv; versions) {
                auto pkgKey = name ~ "@" ~ pv.version_.toString();
                auto pkgVar = varMap_[pkgKey];

                foreach (dep; pv.dependencies) {
                    if (dep.name !in registry_) {
                        // Dependency not available - this version is unusable
                        solver_.addClause([pkgVar.neg()]);
                        continue;
                    }

                    // Find matching versions
                    Literal[] matchingLits;
                    foreach (depVer; registry_[dep.name]) {
                        if (dep.constraint.matches(depVer.version_)) {
                            auto depKey = dep.name ~ "@" ~ depVer.version_.toString();
                            matchingLits ~= varMap_[depKey].pos();
                        }
                    }

                    if (matchingLits.length == 0) {
                        // No matching version - unusable
                        solver_.addClause([pkgVar.neg()]);
                    } else {
                        // If this package is selected, at least one dep version must be
                        // pkgVar → (dep1 ∨ dep2 ∨ ...)
                        solver_.addClause([pkgVar.neg()] ~ matchingLits);
                    }
                }
            }
        }
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

unittest {
    // Simple resolution: A depends on B
    auto resolver = new SATResolver();

    resolver.addPackage(PackageVersion("A", SemVer(1, 0), [
        Dependency("B", VersionRange.gte(SemVer(1, 0)))
    ]));
    resolver.addPackage(PackageVersion("B", SemVer(1, 0)));
    resolver.addPackage(PackageVersion("B", SemVer(2, 0)));

    auto result = resolver.resolve(["A"]);
    assert(result !is null);
    assert("A" in result);
    assert("B" in result);
    assert(result["A"] == "1.0.0");
}

unittest {
    // Version conflict: A needs B>=2, C needs B<2
    auto resolver = new SATResolver();

    resolver.addPackage(PackageVersion("A", SemVer(1, 0), [
        Dependency("B", VersionRange.gte(SemVer(2, 0)))
    ]));
    resolver.addPackage(PackageVersion("C", SemVer(1, 0), [
        Dependency("B", VersionRange.lt(SemVer(2, 0)))
    ]));
    resolver.addPackage(PackageVersion("B", SemVer(1, 0)));
    resolver.addPackage(PackageVersion("B", SemVer(2, 0)));

    auto result = resolver.resolve(["A", "C"]);
    assert(result is null);  // Unsatisfiable
}

unittest {
    // Diamond dependency: A,B both depend on C
    auto resolver = new SATResolver();

    resolver.addPackage(PackageVersion("Root", SemVer(1, 0), [
        Dependency("A", VersionRange.any()),
        Dependency("B", VersionRange.any())
    ]));
    resolver.addPackage(PackageVersion("A", SemVer(1, 0), [
        Dependency("C", VersionRange.gte(SemVer(1, 0)))
    ]));
    resolver.addPackage(PackageVersion("B", SemVer(1, 0), [
        Dependency("C", VersionRange.gte(SemVer(1, 5)))
    ]));
    resolver.addPackage(PackageVersion("C", SemVer(1, 0)));
    resolver.addPackage(PackageVersion("C", SemVer(1, 5)));
    resolver.addPackage(PackageVersion("C", SemVer(2, 0)));

    auto result = resolver.resolve(["Root"]);
    assert(result !is null);
    assert("C" in result);
    // C should be >= 1.5 to satisfy both A and B
    auto cVer = SemVer.parse(result["C"]);
    assert(cVer >= SemVer(1, 5));
}

unittest {
    // Multiple versions of same package
    auto resolver = new SATResolver();

    resolver.addPackage(PackageVersion("App", SemVer(1, 0), [
        Dependency("Lib", VersionRange.range(SemVer(1, 0), SemVer(2, 0)))
    ]));
    resolver.addPackage(PackageVersion("Lib", SemVer(0, 9)));
    resolver.addPackage(PackageVersion("Lib", SemVer(1, 0)));
    resolver.addPackage(PackageVersion("Lib", SemVer(1, 5)));
    resolver.addPackage(PackageVersion("Lib", SemVer(2, 0)));

    auto result = resolver.resolve(["App"]);
    assert(result !is null);
    auto libVer = SemVer.parse(result["Lib"]);
    assert(libVer >= SemVer(1, 0) && libVer < SemVer(2, 0));
}
