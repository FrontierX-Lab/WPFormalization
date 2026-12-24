import Papers.WP.Proof.Statements
import Papers.WP.Proof.Analysis.GevreyOneOptimalTruncation
import Papers.WP.Proof.Geometry.CuspOpeningEnergy
import Papers.WP.Proof.Geometry.CuspOpeningInterpolation
import Papers.WP.Proof.Geometry.CuspOpeningWedge
import Papers.WP.Proof.RandomGeometry.V5BrownianLikelihood
import Papers.WP.Proof.RandomGeometry.V5BrownianPrefixEstimates
import Papers.WP.Proof.RandomGeometry.V5RootMeasureTransfer
import Papers.WP.Proof.Spectral.CriticalDeepAbsorption
import Papers.WP.Proof.Spectral.DeterminantNormalizationTransfer
import Papers.WP.Proof.Spectral.FixedWindowL1Transfer
import Papers.WP.Proof.Spectral.LowEnergyNoAtom
import Papers.WP.Proof.Spectral.PositiveDensityGraphExponent
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Accepted auxiliary results and their boundaries" =>

# v5: Accepted auxiliary results and their boundaries

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::proposition "v5:aux:optimal-truncation" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.Analysis.V5.gevreyOne_optimal_scalar, WP.Analysis.V5.exp_neg_linear_gevrey_one_bound, WP.Analysis.V5.gevreyOne_optimal_remainder")
%%%
source := { document := "paper-v5", spans := #[{ page := "43", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:full-expansion", citation := "Auxiliary result — Numerical postprocessing for linear-order Gevrey-1 optimal truncation", text := some { path := "source/arxiv-v5/08-higher-order.tex", startLine := 88, endLine := 88 } }] }
%%%

*Auxiliary result — Numerical postprocessing for linear-order Gevrey-1 optimal truncation.*

Three general numerical lemmas are proved and independently reviewed. The actual marked/canonical/absolute Gevrey-1 remainders remain unproved; the remainder estimate is an explicit hypothesis of this numerical postprocessing theorem.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Actual explicit arithmetic or numerical postprocessing; the numerical Gevrey remainder remains an explicit premise.
:::

:::proof "v5:aux:optimal-truncation"

See the accepted proof review for the complete statement and explicit hypotheses.

:::

:::proposition "v5:aux:critical-deep-absorption" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Spectral.critical_square_log_monotone, WP.V5.Spectral.critical_deep_absorption, WP.V5.Spectral.critical_deep_absorption_nat, WP.V5.Spectral.critical_deep_exponential_suppression")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, citation := "Auxiliary result — Accepted numerical critical deep-exponent absorption", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 733, endLine := 753 } }] }
%%%

*Auxiliary result — Accepted numerical critical deep-exponent absorption.*

For fixed M and sufficiently small theta,the numerical exponent F\_t(g)-g log(64s)/(128s) is negative eventually uniformly over1<=s<=M sqrt(g),1<=t<=g^theta. This numerical auxiliary does not supply actual geometric tail sums or trace expansions.

*Parameters and scope.* The exact accepted Lean theorem signatures and hypotheses remain authoritative;see audit/v5/wave2-review.md.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Pure numerical auxiliary, with exact original M,theta and common eventual threshold; actual tail sums and critical laws remain unrepresented.
:::

:::proof "v5:aux:critical-deep-absorption"

Accepted public auxiliary proves square-log monotonicity and uniform eventual exponent negativity;actual geometric tail/trace assembly remains separate.

:::

:::proposition "v5:aux:cusp-opening-coordinates" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.CuspOpening.radicand_bounds, WP.V5.CuspOpening.sqrt_bounds, WP.V5.CuspOpening.wedgeWidth_rationalized, WP.V5.CuspOpening.wedgeWidth_bounds, WP.V5.CuspOpening.wedgeWidth_circle, WP.V5.CuspOpening.seam_denominator_bounds, WP.V5.CuspOpening.seamHeight_bounds, WP.V5.CuspOpening.hasDerivAt_wedgeWidth, WP.V5.CuspOpening.wedgeWidth_deriv_bounds, WP.V5.CuspOpening.openingMobius_seam, WP.V5.CuspOpening.hasDerivAt_seamHeight, WP.V5.CuspOpening.seamHeight_deriv_bounds, WP.V5.CuspOpening.wedgeAreaDensity_bounds, WP.V5.CuspOpening.wedgeEnergyDensity_bounds, WP.V5.CuspOpening.wedgeEnergyDensity_intervalIntegrable, WP.V5.CuspOpening.wedgeEnergy_integral_le, WP.V5.CuspOpening.wedgeArea_integral_le, WP.V5.CuspOpening.wedgeInterpolation_seams, WP.V5.CuspOpening.trace_seam_mismatch, WP.V5.CuspOpening.hasDerivAt_wedgeInterpolation_horizontal, WP.V5.CuspOpening.wedgeInterpolation_horizontal_bound, WP.V5.CuspOpening.trace_deriv_bound, WP.V5.CuspOpening.hasDerivAt_wedgeInterpolation_vertical, WP.V5.CuspOpening.width_relative_deriv_bound, WP.V5.CuspOpening.interpolation_coefficient_bounds, WP.V5.CuspOpening.wedgeInterpolation_vertical_bound, WP.V5.CuspOpening.wedgeGradientSquared_bound, WP.V5.CuspOpening.wedge_cross_section_energy") (uses := "v5:eq:opening-generator, v5:eq:wedge-energy, v5:eq:wedge-seam, v5:eq:wedge-width")
%%%
source := { document := "paper-v5", spans := #[{ page := "203", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:cusp-opening", citation := "Auxiliary result — Literal cusp-opening coordinate and wedge estimates", text := some { path := "source/arxiv-v5/appL-cusp-opening.tex", startLine := 92, endLine := 153 } }] }
%%%

*Auxiliary result — Literal cusp-opening coordinate and wedge estimates.*

The literal functions w(y), y\\prime and the seam interpolation satisfy the real/complex coordinate, derivative, cross-section and one-dimensional integral estimates listed in the associated existing Lean declarations. This is a proper subtarget of O.1; it supplies neither the original BMZ surface identification nor the global H^1 construction, probability mixture, root law or full area/energy transport.

*Parameters and scope.* N≥3; distinguish an origin and a target cusp on a WP sphere. F\_\{N,L\} retains the positive BMZ tree and all angular labels and replaces the target leaf by w=v=L/2 before reconstruction and convex-core truncation. The old/new laws live on different moduli spaces. For bounded L the mixture failure constant is uniform in N. The height bound holds for every H≥2 uniformly in N. Opening-energy constants are independent of N and other short curves; LY must be uniformly sufficiently small.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Accepted coordinate, derivative and scalar integral subclaims only. No actual BMZ gluing, H1 form, mixture law, support measure or full opening transport is included.
:::

:::proof "v5:aux:cusp-opening-coordinates"

Existing canonical coordinate proofs only; audited source association is retained without broadening its scope.

:::

:::proposition "v5:aux:fixed-window-transfers" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.Spectral.abs_sub_eq_difference_add_deficit, WP.Spectral.integral_abs_sub_eq_difference_add_deficit, WP.Spectral.l1_distance_tendsto_zero_of_matching_means, WP.Spectral.normalized_integral_abs_sub_eq, WP.Spectral.l1_limit_of_matching_means_and_deficit, WP.Spectral.positive_graph_exponent_from_stable_complexity, WP.Spectral.positive_graph_exponent_connected_bound, WP.Spectral.positive_graph_exponent_le_roots, WP.Spectral.positive_graph_exponent_eq_roots_iff, WP.Spectral.positive_graph_exponent_nonleading, WP.Spectral.l1_div_deterministic_tendsto, WP.Spectral.geometric_determinant_normalized_identity, WP.Spectral.determinant_l1_of_selberg_l1, WP.Spectral.no_atom_zero_of_sqrt_mass_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "239", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-count-matching", citation := "Source convention or proof step — General auxiliary transfers, with actual WP inputs still unproved", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 185, endLine := 211 } }] }
%%%

*General auxiliary transfers, with actual WP inputs still unproved.*

The accepted Lean package proves algebraic L1 matching, graph-exponent inequalities, determinant normalization transfer and no-atom transfer under their explicit hypotheses. It does not prove the actual WP means, deficits, graph weights, orbital laws or Selberg/Mellin identifications.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

These accepted general transfer helpers are not yet connected to the actual WP spectral-law proofs. Their isolation records that outstanding connection.
:::

:::proof "v5:aux:fixed-window-transfers"

Retained auxiliary results may be reused once their explicit hypotheses have been proved for the paper objects.

:::

:::proposition "v5:aux:brownian-prefix-transfers" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.BrownianPrefix.sum_tail_le_truncation, WP.V5.BrownianPrefix.sum_tail_le_sqrt, WP.V5.BrownianPrefix.tailBad_antitone, WP.V5.BrownianPrefix.tailBad_measurable, WP.V5.BrownianPrefix.tailBad_iInter, WP.V5.BrownianPrefix.tailBad_measure_tendsto_zero, WP.V5.BrownianPrefix.overlap_deficit_le_bad, WP.V5.BrownianPrefix.overlap_tendsto_one, WP.V5.BrownianPrefix.terminal_bad_tendsto_zero, WP.V5.BrownianPrefix.normalized_likelihood_lower, WP.V5.RootMeasure.absolutelyContinuous_of_approx_domination, WP.V5.RootMeasure.absolutelyContinuous_of_cutoff_domination, WP.V5.RootMeasure.ae_property_of_cutoff_domination")
%%%
source := { document := "paper-v5", spans := #[{ page := "259", pdf := some { path := "source/paper-v5.pdf" }, citation := "Auxiliary result — Accepted generic Brownian prefix and root-measure helpers", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 113, endLine := 165 } }] }
%%%

*Auxiliary result — Accepted generic Brownian prefix and root-measure helpers.*

Thirteen accepted probability and measure lemmas cover finite-sum tail truncation, decreasing coefficient bad sets, overlap-deficit estimates, terminal bad-set transfer, normalized-likelihood algebra, and approximate/cutoff domination of measures. These generic lemmas establish neither the actual BC prefix likelihood nor the growing-ball or Brownian-plane theorem.

*Parameters and scope.* Use the exact accepted Lean hypotheses; no actual BC tree/kernel/geometry instance has been associated. The root-measure domination helpers are reusable auxiliary infrastructure and not a proof of the actual full-area root law.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Exactly the old generic auxiliary target. No actual BC/WP law or main theorem is thereby proved.

These accepted general probability helpers are not yet connected to the complete area-rooted geometric coupling. Their isolation records that outstanding connection.
:::

:::proof "v5:aux:brownian-prefix-transfers"

Existing canonical code is preserved. No private unmerged BC tree package is associated with a paper target.

:::
