# WPFormalization

Lean 4 proofs for [*Uniform large-genus asymptotics of Weil–Petersson volumes*](https://arxiv.org/abs/2610.35492v5), version 5.

[Theorem 1.1](Papers/WP/MainResult.lean#L12) · [Results by paper number](docs/RESULTS.md) · [Verification and scope](docs/VERIFICATION.md) · [中文导读](docs/README.zh-CN.md)

**Stage two passed the project's G2 checks.** All 689 results classified as `paper_new` have status `VERIFIED`. The registry also contains 327 entries outside that set. The [G2 record](audit/g2.json) covers the registered checks. The [scope notes](docs/VERIFICATION.md) explain the manuscript revisions and the limits of the correspondence.

## Read the proof

Theorem 1.1 gives an expansion of the normalized Weil–Petersson volume at large genus, uniformly in the number of cusps. The factorial bound on the remainder yields an exponentially small error when the truncation order grows linearly with the genus.

1. Read the [quantified statement](Papers/WP/Challenge/Main.lean#L16) for an intersection theory and a geometric model.
2. Follow [the geometric construction](Papers/WP/Main.lean#L16) to see which objects realize those parameters.
3. Inspect [`WP.actual_theorem_one_one`](Papers/WP/MainResult.lean#L12) and the [cutoff at ⌊tg⌋](Papers/WP/MainResult.lean#L18). The latter works for every sufficiently small positive `t`.

## Check a checkout

Run these commands at the repository root. The first check uses Python 3.9+ and the files in this checkout. It checks the snapshot and recorded evidence without compiling Lean.

```sh
python3 scripts/check_release.py
python3 scripts/lookup.py 1.1
```

For a Lean build, use elan with the [pinned toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json). The first build needs network access and substantial local storage.

```sh
lake exe cache get
lake build +Papers.WP.MainResult
lake env lean --stdin <<'LEAN'
import Papers.WP.MainResult
#check WP.actual_theorem_one_one
#print axioms WP.actual_theorem_one_one
#print axioms WP.actual_theorem_one_one_linear_floor
LEAN
```

| Goal | Command |
| --- | --- |
| Compile the paper library | `lake build Papers.WP` |
| Compile the 1,062 targets in the archived build list | `python3 scripts/check_release.py --build` |
| Compile the Verso blueprint | `lake build WPBlueprint` |
| Check the vendored Jordan–Schönflies sources | `python3 scripts/check_planar_jordan_vendor.py` |

Bare `lake build` selects only the shared default libraries. Rebuilding the recorded targets is one part of the original [verification process](docs/VERIFICATION.md).

## Source map

| Location | Contents |
| --- | --- |
| [Papers/WP/Proof](Papers/WP/Proof) | Proof modules, geometric realizations and applications |
| [Common](Common) and [Math](Math) | Shared infrastructure and mathematical libraries |
| [WPBlueprint](WPBlueprint/Blueprint.lean) | Verso chapters and dependency references |
| [WPFormalization](WPFormalization) | Compatibility imports for earlier names. See [module migration](MIGRATION.md). |
| [audit](audit) | Targets, declarations, obligations, dependencies, source hashes and recorded checks |
| [Vendor](Vendor/README.md) | Adapted upstream Lean sources with attribution and licenses |

The [earlier v3 stage-one snapshot](https://github.com/FrontierX-Lab/WPFormalization/tree/a4cbfea43f77f03170195cdf3518333b8576f5c2) is preserved in Git history. This branch contains the v5 buildable snapshot, its verification data and reading guides. Paper attachments, generated sites and local build products are omitted.

See the [repository license](LICENSE) and the [third-party notices](Vendor/README.md).
