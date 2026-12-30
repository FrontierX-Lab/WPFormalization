# WPFormalization

Lean 4 formalization of results from [*Uniform large-genus asymptotics of Weil–Petersson volumes and phase transitions of random hyperbolic surfaces* (v6)](https://arxiv.org/abs/2610.35492v6).

**G2 passed on 24 December 2026.** The checks covered the [manuscript reviewed before the v6 release](docs/VERIFICATION.md). All **689** registered paper contributions were verified and all **138** proof obligations were resolved. An independent replay of the archived checks reproduced the [G2 result](audit/g2.json).

[Main theorem](Papers/WP/MainResult.lean#L12) · [Results by paper number](docs/RESULTS.md) · [Verification and scope](docs/VERIFICATION.md) · [中文流程与验收结果](docs/README.zh-CN.md)

## Main result

Theorem 1.1 gives a large-genus expansion of the normalized Weil–Petersson volume, uniformly in the number of cusps. The factorial remainder bound gives exponentially small error at truncation order ⌊tg⌋ for every sufficiently small fixed positive *t*. The exponential decay rate may depend on *t*.

The Lean statement below identifies the intersection theory and geometry used in the proof. The [linear cutoff theorem](Papers/WP/MainResult.lean#L18) gives the final assertion separately.

```lean
theorem actual_theorem_one_one :
    Papers.WP.Challenge.absoluteExpansion jointTheory jointGeometry :=
  joint_absolute_expansion
```

## Formalization workflow

1. **Register the statements.** Map paper labels to [targets](audit/targets.json) and record their [dependencies](audit/dependency-graph.json). The [result index](docs/RESULTS.md) links 26 theorems and 11 corollaries directly to Lean declarations.
2. **Prove the parameterized results.** Stage one states the mathematical hypotheses explicitly. For Theorem 1.1, compare the [independent statement](Papers/WP/Challenge/Main.lean#L16) with the [parameterized proof](Papers/WP/Proof/Statements/V5/HigherOrder/GevreyOneStatements.lean#L213).
3. **Construct the objects and apply the proofs.** Stage two proves the external inputs and checks that the interfaces use compatible objects. Follow the [geometric realization](Papers/WP/Main.lean#L16) to [`WP.actual_theorem_one_one`](Papers/WP/MainResult.lean#L12). The [application index](audit/application-locations.json) locates the corresponding results across the project.
4. **Build and audit.** Compile the [recorded Lake targets](audit/build-targets.txt), check declaration axioms, and validate the [Verso blueprint](WPBlueprint/Blueprint.lean) against the dependency graph.
5. **Run G2 and replay it.** The project checked the registry, proof inputs, build records and generated site. It then unpacked the delivery archive in a fresh directory and repeated the checks. The two records agree after excluding the working directory. See the [evidence summary](audit/evidence.json).

## G2 acceptance results

| Check | Recorded result | Evidence |
| --- | --- | --- |
| Paper contributions | 689 of 689 marked `VERIFIED` | [Targets](audit/targets.json) |
| Proof obligations | 138 of 138 resolved, including 101 external inputs | [Obligations](audit/obligations.json) |
| Declaration audit | 1,830 checked, no `sorryAx` or custom axioms found | [Axioms](audit/axioms.json) |
| Lean build and source scan | 1,062 build targets passed, 46,872 files scanned with no reported placeholders | [Build and scan](audit/evidence.json) |
| Blueprint and registry | Graph validated for 1,016 targets and 3,753 dependency edges | [G2 record](audit/g2.json) |
| Final gate | No errors, warnings or failures. All three review queues were empty. | [G2 record](audit/g2.json) |

**Scope.** The registry contains a further 327 entries outside the `paper_new` set. They retain status `INCOMPLETE` and include definitions, literature references and items pending review. The formalization follows the revised manuscript and the authors’ 1 December 2026 correction to Appendix V.4. The [scope notes](docs/VERIFICATION.md) explain the Huang estimates, the fixed-genus error rate and the limits of the comparisons in Appendices M, N and V.

## Verify a checkout

Run the following from the repository root with Python 3.9 or later. The first command checks 47,266 file hashes, seven checkpoint inputs, registry links, recorded axioms and declaration locations offline. The second locates Theorem 1.1.

```sh
python3 scripts/check_release.py
python3 scripts/lookup.py thm:intro-absolute
```

To compile the main theorem and inspect its axiom dependencies, use elan with the pinned [Lean 4.34.1 toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json). The first build needs network access and substantial disk space.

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
| Rebuild the 1,062 archived targets | `python3 scripts/check_release.py --build` |
| Compile the Verso blueprint | `lake build WPBlueprint` |
| Check the vendored Jordan–Schönflies sources | `python3 scripts/check_planar_jordan_vendor.py` |

Bare `lake build` selects only the shared default libraries. The full G2 replay also uses the archived verification scripts, original receipts and rendered site. This repository provides the proof sources, build inputs and recorded evidence. The [verification guide](docs/VERIFICATION.md) describes the scope of each check.

## Source map

- [Papers/WP/Proof](Papers/WP/Proof) contains the paper proofs, geometric constructions and applications.
- [Common](Common) and [Math](Math) provide shared infrastructure and mathematical libraries.
- [WPFormalization](WPFormalization) provides compatibility imports. See the [module map](MIGRATION.md).
- [audit](audit) contains the declaration registry, dependency graph, source hashes and verification records.

See the [repository license](LICENSE) and [third-party notices](Vendor/README.md).
