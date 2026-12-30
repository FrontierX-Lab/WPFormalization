# Verification and manuscript scope

[Project overview](../README.md) · [Result index](RESULTS.md) · [G2 receipt](../audit/g2.json)

The authors posted [arXiv v6](https://arxiv.org/abs/2610.35492v6) on 28 December 2026, four days after G2. The [result index](RESULTS.md) uses the numbering and pages of the reviewed manuscript. Target IDs and Lean module names retain their original `v5` and `V5` prefixes so the archived checks remain reproducible.

The proof snapshot comes from commit `75e801b2c66b97fb667348e6871804986cc84773` of the working project. The publication commit has its own Git history. The [evidence summary](../audit/evidence.json) records the archive digest, the original receipt and replay digests, the manuscript fingerprints and the recorded build and scan results. The original and replayed G2 records agree after removing the working directory.

## What passed

| Check | Recorded outcome | Inspect |
| --- | --- | --- |
| G2 | Passed with empty re-verification, ready and unknown-dependency queues | [Gate record](../audit/g2.json) |
| Paper contributions | All 689 `paper_new` targets have status `VERIFIED` | [Target index](../audit/targets.json) |
| Registered declarations | 1,830 checked. The recorded axiom sets contain only `propext`, `Classical.choice` and `Quot.sound` or a subset of these. | [Registry](../audit/statement-registry.json) · [Axiom records](../audit/axioms.json) |
| Obligations | 138 resolved, including 101 external inputs | [Obligation index](../audit/obligations.json) |
| Dependencies | 3,753 registered edges. The Verso graph check passed. | [Graph](../audit/dependency-graph.json) |

The project tracks 1,016 targets in total. The other 327 have category `needs_verification` and status `INCOMPLETE`. Their classifications are 148 paper definitions, 123 known external items, 38 pending review, 17 library items and one infrastructure item. These classifications and the 101 external proof obligations count different things.

A registered theorem can take explicit mathematical parameters. An axiom report alone cannot establish that those parameters describe the intended objects. For example, [Theorem 1.1](../Papers/WP/MainResult.lean#L12) instantiates the [independent statement](../Papers/WP/Challenge/Main.lean#L16) with `jointTheory` and `jointGeometry`. The registry retains the historical name of each proof root. The [application index](../audit/application-locations.json) records 774 distinct supplementary declarations used for 443 targets. A target without a separate application entry can still have a registered proof.

## Look up a statement

```sh
python3 scripts/lookup.py v5:thm:intro-absolute
python3 scripts/lookup.py U.4
python3 scripts/lookup.py joint_fixed_genus
```

A number can identify both a theorem and an equation. Use the target ID for an exact match. The [declaration index](../audit/declaration-locations.json) covers names across both categories, including references into the pinned Mathlib source. The target index preserves paper source labels, pages and bookmarks. A path beginning with `source/arxiv-v5/` identifies a manuscript file. Those files are separate from the Lean checkout. Page references follow the reviewed manuscript `paper_v5_new.pdf` and can differ between versions.

## Manuscript differences and limits

The following points matter when comparing the proofs with the manuscript. The linked files identify the precise Lean statements. G2 checks a defined set of targets and dependencies. It does not certify that every intermediate step in every paper version has the same formulation.

- **Appendices J and S, Huang estimates.** The [positive-boundary formulation](../Papers/WP/Proof/Spectral/PositiveNonsimpleFunctional/SourceScope.lean#L20) uses the same marked geometric family throughout. It gives access to [pointwise control on its actual carrier](../Papers/WP/Proof/Spectral/Huang/RecordSource/NativeIntegrationSupport.lean#L31) and [the orbital integrals](../Papers/WP/Proof/Spectral/Huang/RecordSource/NativeIntegrationSupport.lean#L82). An earlier unrestricted interface allowed changing individual fibres on a null set while preserving the outer integral. That interface cannot justify the proposed pointwise estimate.
- **Appendix U, equation (U.4), p. 235.** The [marked coefficient result](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointCuspBounds.lean#L63) retains the leading equivalence. The [fixed-genus volume estimate](../Papers/WP/Proof/Volumes/FixedGenusCuspRate.lean#L133) gives a relative error of order `(n + 1)⁻¹ᐟ²`. A [genus-two obstruction](../Papers/WP/Proof/Volumes/FixedGenusTwoCuspAsymptotic.lean#L301) excludes the stronger inverse-count bound proposed in an earlier proof interface.
- **Appendix V.4, p. 243, after (V.11).** The comparison uses the 1 December 2026 author correction. The endpoint at 1 contributes when the scattering determinant has a pole there. The one-cusp case has a separate argument. The general statement does not count 1 unconditionally.
- **M.1, pp. 195–197.** The proofs cover the compatible cut components used in the WP applications. The review did not establish a general representation theorem for an arbitrary bordered surface preserving all the required Neumann data.
- **N.1, pp. 199–203.** The construction reaches the quantitative cutoff conclusion using time-one estimates and smoothing. A proof of every intermediate all-time heat-semigroup identity remains outside this comparison.

## Reproduce the checks

Run `python3 scripts/check_release.py` from the repository root. It verifies the [manifest](../audit/sources.sha256) against 47,256 Lean files, [seven checkpoint inputs](../audit/proof-inputs.json) and three version or build files. It checks the registry, recorded axiom lists and source locations. The archived source scanner covered 46,872 files. The manifest also includes vendored sources and archived blueprint imports.

Use `python3 scripts/check_release.py --build` to run Lake on the [1,062 recorded targets](../audit/build-targets.txt). See the [build commands](../README.md) to inspect the main result with Lean. Rebuilding targets does not regenerate the stage-two gate or manuscript review. The published JSON files contain the recorded checks and selected registry fields. Original working directories, review logs and generated HTML have been omitted.

The proof build and `lake build WPBlueprint` use the checked-in sources. The optional [site entry point](../WPBlueprintMain.lean) also copies four PDFs and the TeX files under `source/arxiv-v5/` after rendering. It requires a separate local manuscript collection. No manuscript files are needed for the proof checks.
