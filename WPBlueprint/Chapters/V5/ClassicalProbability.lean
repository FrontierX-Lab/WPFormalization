import Papers.WP.Proof.Statements
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.Dini
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Geometry.ActualCompleteGeometricPrimitiveCount
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.GaussBonnet
import Papers.WP.Proof.Geometry.ActualCuspOccupationEvent
import Papers.WP.Proof.Geometry.ActualUnitCuspCoordinates
import Papers.WP.Proof.Geometry.ActualUnitCuspMetric
import Papers.WP.Proof.Geometry.ActualWideCuspOccupation
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Geometry.CofiniteDeckGeneration
import Papers.WP.Proof.Geometry.CuspProjectionArea
import Papers.WP.Proof.Geometry.PointedProbabilityDefinitions
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Geometry.V5MeasuredReconstruction
import Papers.WP.Proof.Local.BallBorel.ParabolicRootEvent
import Papers.WP.Proof.Local.CosetUnfolding.PhysicalCovolume
import Papers.WP.Proof.Local.T0.PSLThinPrimitive
import Papers.WP.Proof.Local.V5TreeActions
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Math.Probability.BrownianMinimumReflection
import Papers.WP.Proof.Probability.CompactVaguePairing
import Papers.WP.Proof.Probability.MarkedFirstPointConvergence
import Papers.WP.Proof.Probability.MarkedPoissonFirstPointData
import Papers.WP.Proof.Probability.OriginalFiniteExcursionPositiveBridge
import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix
import Papers.WP.Proof.Probability.OriginalPinnedRadialWindowCutoffs
import Papers.WP.Proof.Probability.OriginalPinnedRadialWindowResampling
import Papers.WP.Proof.Probability.OriginalPinnedRadialWindows
import Papers.WP.Proof.Probability.OriginalRadialGapMarkov
import Papers.WP.Proof.Probability.OriginalRadialPinningDensity
import Papers.WP.Proof.Probability.OriginalRadialPositiveBridge
import Papers.WP.Proof.Probability.OriginalRadialTerminalBall
import Papers.WP.Proof.Probability.OriginalRadialWienerFutureMinimum
import Papers.WP.Proof.Probability.OriginalRadialWienerMinimum
import Papers.WP.Proof.Probability.OriginalRadialWienerPathLaw
import Papers.WP.Proof.Probability.OriginalWienerBridgeConditioning
import Papers.WP.Proof.Probability.OriginalWienerBridgeThreshold
import Papers.WP.Proof.Probability.OriginalWienerPinnedRadialScaling
import Papers.WP.Proof.Probability.OriginalWienerPositiveBridgeKernel
import Papers.WP.Proof.Probability.OriginalWienerTerminalPinning
import Papers.WP.Proof.Probability.OriginalWienerVectorBridge
import Papers.WP.Proof.Probability.PointMeasureCountConvergence
import Papers.WP.Proof.Probability.PoissonClusterLaplace
import Papers.WP.Proof.Probability.PoissonIntegralMomentsConstruction
import Papers.WP.Proof.Probability.PoissonLaplaceFunctional
import Papers.WP.Proof.Probability.PoissonProcessExistence
import Papers.WP.Proof.Probability.Skorokhod.Representation
import Papers.WP.Proof.Probability.UniformMinimumDensity
import Papers.WP.Proof.Probability.V5BrownianClassicalStatements
import Papers.WP.Proof.Probability.V5ConditionalProbabilityTransportStatements
import Papers.WP.Proof.Probability.V5ProbabilityTransportStatements
import Papers.WP.Proof.Probability.V5SpineClassical.ErgodicPointwise
import Papers.WP.Proof.RandomGeometry.V5BCFiniteDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGCanonicalTangent
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGLifetimeCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticObjects
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteMatrixReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGActualLifetimeTripletDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGOriginalLifetimePair
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPlaneTailDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPlaneTailReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOrdinaryLeafClockSized
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualProbabilityKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualStationarity
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.JointMeasurability
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.ActualOrientedSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineTypeDomination.HBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.ActualBracket
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.RangeAverage
import Papers.WP.Proof.RandomGeometry.V5BrownianAnalyticDefinitions
import Papers.WP.Proof.Spectral.V5PoissonMappingStatements
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.MeasurePrimitives
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Classical inputs: probability and local limits" =>

# v5: Classical inputs: probability and local limits

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::proposition "v5:ext:poisson-integral-moments" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Probability.PoissonIntegral.poisson_integral_moments_prefix")
%%%
source := { document := "paper-v5", spans := #[{ page := "77", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Bounded Poisson integral moments", text := some { path := "source/arxiv-v5/14c-critical-spectrum.tex", startLine := 92, endLine := 106 } }] }
%%%

*Bounded Poisson integral moments.*

For a bounded measurable compactly supported real function $`f` and an actual PPP of intensity $`\mu`, the random integral has all finite moments, expectation $`\int f\,d\mu` and variance $`\int f^2\,d\mu`.

*Parameters and scope.* Actual PPP on nonnegative reals; locally finite intensity. Test measurable, uniformly bounded and supported in a compact prefix. No abstract moment field is assumed.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. General genuine PPP theorem. In the application f is the actual pants count kernel, whose boundedness/support are separate geometry.
:::

:::proof "v5:ext:poisson-integral-moments"

Existing project construction derives bounded signed test moments from window count laws by simple approximation and dominated convergence.

:::

:::theorem "v5:ext:poisson-mapping-void" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.poisson_mapping_void") (uses := "v5:def:point-process, v5:def:poisson-process")
%%%
source := { document := "paper-v5", spans := #[{ page := "85", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Poisson mapping and void laws", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 137, endLine := 147 } }] }
%%%

*Unnumbered — Poisson mapping and void laws.*

If Q is a Poisson random measure with intensity mu and a measurable map beta has locally finite pushforward measure nu,then its pushed-forward counting measure is Poisson with intensity nu,including multiplicities. A finite-intensity Borel set B is empty with probability exp(-nu(B));atomless intensity gives a simple process.

*Parameters and scope.* Measurability of beta and local finiteness of its pushforward must be proved for the actual model; they are not hypotheses to add to the final paper theorem without realization.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original general measurable Poisson mapping, multiplicity retention, finite-intensity void formula and simultaneous simplicity for diffuse intensity are proved at the registered type, with only standard logical axioms.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:poisson-mapping-void"

Used at14f137–147 andappQ613–619. General Poisson probability theory input; exact independent source locator not supplied here. Mathlib has scalar Poisson distribution but no ready complete random-measure mapping theorem located.

:::

:::proposition "v5:ext:hopf-tsuji-sullivan" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "101", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Brownian recurrence, Poincaré divergence, and Liouville ergodicity", text := some { path := "source/arxiv-v5/14p-local-conformal-phase.tex", startLine := 94, endLine := 102 } }] }
%%%

*Brownian recurrence, Poincaré divergence, and Liouville ergodicity.*

For a complete connected oriented hyperbolic surface $`S=\mathbb H^2/\Gamma` with torsion-free discrete Fuchsian group $`\Gamma`, Brownian recurrence is equivalent to divergence of $`\sum_{\gamma\in\Gamma}e^{-d(z,\gamma z)}` and to ergodicity of the geodesic flow on $`T^1S` for Liouville measure. Convergence/divergence does not depend on $`z`.

*Parameters and scope.* Complete quotient, curvature −1, possibly infinite area; Liouville measure is not normalized to a probability. No finite generation or cofinite hypothesis.

*Formalization boundary.* Task2 BLOCKED: The actual native unit-speed geodesic flow, its Liouville measure and ergodicity proposition are defined. NativeHopfTsujiSullivanAt states the exact classical Poincaré-divergence and Liouville-ergodicity equivalence as an explicit premise. The complete original-metric Brownian process, its lifetime and recurrence definition and the recurrence criterion on the same quotient remain open. Required definitions: The actual native unit-speed geodesic flow, its Liouville measure and ergodicity proposition are defined. NativeHopfTsujiSullivanAt states the exact classical Poincaré-divergence and Liouville-ergodicity equivalence as an explicit premise. The complete original-metric Brownian process, its lifetime and recurrence definition and the recurrence criterion on the same quotient remain open.

*Literature.* [SullivanErgodic — On the ergodic theory at infinity of an arbitrary discrete group of hyperbolic motions (1981), pp.465–496](https://doi.org/10.1515/9781400881550-035) [BHS — §1.1, list of equivalent type conditions](https://arxiv.org/html/2011.03166v3#S1.SS1)
:::

:::proof "v5:ext:hopf-tsuji-sullivan"

External Hopf–Tsuji–Sullivan theorem with the quotient Green/Poincaré-series criterion. BHS §1.1 explicitly lists these equivalences; the source paper explains Green decay like e^(−d).

:::

:::lemma_ "v5:ext:bc-sphere-local-limit" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:ext:bc-branching-leaf")
%%%
source := { document := "paper-v5", spans := #[{ page := "102", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — BC fixed-radius local limits for distinguished and actual area roots", text := some { path := "source/arxiv-v5/14o-brownian-plane.tex", startLine := 16, endLine := 19 } }] }
%%%

*BC fixed-radius local limits for distinguished and actual area roots.*

Let $`S_n` have the WP law on spheres with $`n+1` cusps. BC Theorem 34 proves $`(S_n,x_{e_\varnothing})\Longrightarrow(S_\infty,x)=(\operatorname{Glue}(T_\infty),x_{e_\varnothing})` and $`(S_n,o_n)\Longrightarrow(S_\infty^*,o_\infty)=(\operatorname{Glue}(T_\infty^*),o_\infty)`. Here $`o_n` is conditionally uniform full hyperbolic area, and, conditionally on the glued rerooted tree, $`o_\infty` is uniform area in the distinguished ideal triangle. For EVERY FIXED $`r>0`, the corresponding rooted hyperbolic ball laws converge in total variation (for each of the two root conventions). The construction in Lemma 33 gives a surface with countably many nonaccumulating cusps, no boundary, and unfilled topology $`\mathbb R^2\setminus\mathbb Z^2`; rerooting changes its marked point.

*Parameters and scope.* n≥2; x\_e∅ is the BC distinguished incoming-edge point, not a uniform area root. T∞ has the leaf-rooted type-zero law; T∞\* is the rerooted Corollary 22 law. The stars distinguish the area-rooted law. All radius quantifiers precede n→∞; this theorem does not provide a growing-radius estimate.

*Formalization boundary.* Task2 BLOCKED: No actual finite/infinite Brownian excursion/snake coding, quotient metric, natural Lebesgue volume, marked root or compatible WP contour/area representation. A chosen arbitrary measured law or coupling field would assume the target.

*Literature.* [BC — Lemma 33, Theorem 34, Remark 35 and proof; Corollary 22](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bc-sphere-local-limit"

BC Theorem 34 glues its actual tree local limits using negative labels along the spine and Lemma 33. The actual uniform full-area root comes from rerooting at a uniform ideal triangle and then sampling its normalized triangle area. Its fixed-radius TV conclusion and both root laws were checked in the primary text.

:::

:::definition "v5:ext:bp-metric-topology-background" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "102", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical GHP/GP and Gromov-vague topology references", text := some { path := "source/arxiv-v5/14o-brownian-plane.tex", startLine := 48, endLine := 55 } }] }
%%%

*Classical GHP/GP and Gromov-vague topology references.*

ADH supplies the exponential integral of capped compact pointed GHP ball distances on locally compact length spaces. GPW supplies the Gromov–Prokhorov support-based metric-measure convention; ALW supplies the pointed locally finite Gromov-vague setting. The current paper explicitly extends its ball-distance formula to proper possibly nonlength spaces with a marked root outside the support.

*Parameters and scope.* Do not apply ADH length-space theorems without checking the domain; root-outside-support and nonlength prelimit compatibility are proved separately in this paper.

*Formalization boundary.* Task2 BLOCKED: The original compact finite rooted GP separation and localized rooted GP characterization are proved on their original measure spaces, including nonfull supports and roots outside them. The broader external topology group still includes the remaining ADH topology inputs. Required definitions: The broader external topology group still includes the remaining ADH topology inputs.

*Literature.* [ADH — A note on the GHP distance, EJP 18 (2013), article 14](https://doi.org/10.1214/EJP.v18-2116) [GPW — Convergence in distribution of random metric measure spaces, PTRF 145 (2009)](https://doi.org/10.1007/s00440-008-0169-3) [ALW — The gap between Gromov-vague and Gromov–Hausdorff-vague topology, SPA 126 (2016)](https://doi.org/10.1016/j.spa.2016.02.009)

This is a background survey of possible metric-measure topologies, not a proof premise. The actual convergence and limit-law identification obligations are separate.
:::

:::proof "v5:ext:bp-metric-topology-background"

Background definition references, not a single external theorem proving the entire new local-distance extension.

:::

:::theorem "v5:ext:bp-radial-area" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:def:bp-brownian-coding")
%%%
source := { document := "paper-v5", spans := #[{ page := "103", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Brownian-plane radial measure has positive smooth density", text := some { path := "source/arxiv-v5/14o-brownian-plane.tex", startLine := 121, endLine := 125 } }] }
%%%

*Brownian-plane radial measure has positive smooth density.*

For the Brownian plane, the pushforward $`\Gamma` of natural volume by $`x\mapsto D_\infty(\rho_\infty,x)` has a continuously differentiable density $`L_t^\infty` on $`\mathbb R_+`, with $`L_0^\infty=\dot L_0^\infty=0` and $`L_t^\infty>0` for every $`t>0` almost surely. Thus each positive sphere has zero volume and positive-radius ball volumes are finite, continuous and positive.

*Parameters and scope.* Natural coding-volume normalization; the statement is simultaneous for all t>0 almost surely, not just one fixed radius.

*Formalization boundary.* Task2 BLOCKED: For the canonical proper Brownian plane, fixed positive radius spheres have zero area and the actual proper plane law scales exactly. The code also gives a radial geodesic from the marked root. The stronger almost sure absolute continuity of the entire radial measure is the separately registered published input from Le Gall, Proposition 1. Required definitions: The stronger almost sure absolute continuity of the entire radial measure is the separately registered published input from Le Gall, Proposition 1.

*Literature.* [LeGallArea — Proposition 1](https://arxiv.org/html/2504.15860v2)
:::

:::proof "v5:ext:bp-radial-area"

External result used for ball-restriction continuity and the radial profile. Proposition 1 was independently checked in the cited arXiv version.

:::

:::lemma_ "v5:ext:bp-riemannian-spheres-null" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "103", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Riemannian distance spheres have zero area", text := some { path := "source/arxiv-v5/14o-brownian-plane.tex", startLine := 127, endLine := 128 } }] }
%%%

*Riemannian distance spheres have zero area.*

On a smooth Riemannian surface with its Riemannian area, for any point $`o` and any radius $`r\ge0`, the distance sphere $`\{x:d(o,x)=r\}` has area zero. Hence the full-area ball-volume profile is continuous and nondecreasing.

*Parameters and scope.* All radii, rather than merely almost every radius; complete hyperbolic surfaces in the application.

*Formalization boundary.* Task2 BLOCKED: The exact paper application is to both original complete hyperbolic prelimit quotients. Every real-radius sphere has zero original hyperbolic area there. The original full-area profiles are jointly continuous in root and radius and monotone at all positive scale choices. The stated hyperbolic application is verified. The full result for arbitrary smooth Riemannian surfaces retains its registered general input. Required definitions: The full result for arbitrary smooth Riemannian surfaces retains its registered general input.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* uncited in v5 — 14o-brownian-plane.tex:127–128
:::

:::proof "v5:ext:bp-riemannian-spheres-null"

The source uses this classical geometric fact without a citation. A precise independent locator has not been verified in this extraction; do not silently classify its entire downstream profile result as external.

:::

:::proposition "v5:ext:marked-poisson-first-arrival" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Probability.markedPoissonFirstPointData, WP.Probability.markedFirstPointConvergence")
%%%
source := { document := "paper-v5", spans := #[{ page := "161", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Marked PPP first arrival and its convergence criterion", text := some { path := "source/arxiv-v5/appF0-short-curves.tex", startLine := 199, endLine := 208 } }] }
%%%

*Marked PPP first arrival and its convergence criterion.*

A product-intensity marked PPP has an almost surely unique finite first atom and the usual exponentially weighted first-arrival law. Under vague convergence, prefix finiteness, vanishing invalid-selection probability and uniform high-mark no-escape, any measurable first-point selectors converge to that law.

*Parameters and scope.* Diffuse locally finite time intensity with infinite total mass; finite nonzero mark measure; actual product-intensity PPP. For convergence: measurable selectors, limiting unique first point, actual all-mark prefix finiteness, negligible invalid-selection event and high-mark no-escape.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. General probability theorem about genuine point measures and laws. No claim that a WP sample or a geometric selector instance is constructed.

*Literature.* Last–Penrose — Lectures on the Poisson Process,§7.2 Theorem7.4(i),n=1;Corollary7.5,enumeration(7.7)/Exercise7.4; locator from approved project external interface Kallenberg2002 — Theorems4.27/4.28 andA2.3, derived finite-window corollary, as recorded in approved project interface
:::

:::proof "v5:ext:marked-poisson-first-arrival"

Existing current project producers realize the full first-arrival-data and first-point-convergence interfaces; they do not assume the paper-specific type tail or geometric planarity conclusions.

:::

:::proposition "v5:ext:point-process-criteria" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Probability.pointMeasure_vague_of_count_vectors_proved, WP.Probability.pointMeasure_vague_of_semiring_count_laws_proved, WP.Probability.pointMeasure_vague_of_semiring_mixed_factorials_proved")
%%%
source := { document := "paper-v5", spans := #[{ page := "170", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Count-vector and factorial-moment criteria for genuine vague convergence", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 293, endLine := 303 } }] }
%%%

*Count-vector and factorial-moment criteria for genuine vague convergence.*

Convergence of count vectors on all finite families of target continuity windows implies weak convergence in the original compact-test vague topology. For an actual PPP law, disjoint semiring count laws suffice; convergence of every mixed factorial moment to the corresponding product-Poisson moments implies those count laws.

*Parameters and scope.* E lcsc Hausdorff, measurable Borel; eventually probability source measures and AE-measurable processes; regular locally finite intensity, continuity-window basis, disjoint-window mixed-factorial limits and actual target PPP law.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. General point-measure theorem. Application to random surfaces retains the original geometric spectra, their measurability and count calculations as separate obligations.

*Literature.* [Kallenberg — Chapter4 cited by paper; exact theorem numbers not supplied](https://doi.org/10.1007/978-3-319-41598-7)
:::

:::proof "v5:ext:point-process-criteria"

Existing project theorems were read at their exact types; they prove genuine vague convergence and do not assume the paper-specific random-surface moment limits.

:::

:::proposition "v5:ext:point-process-mapping" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Probability.lawConverges_comp_of_eventually_ae_continuous, WP.Probability.compactBorelVaguePairing")
%%%
source := { document := "paper-v5", spans := #[{ page := "171", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Almost surely continuous mapping of vague laws", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 334, endLine := 365 } }] }
%%%

*Almost surely continuous mapping of vague laws.*

If laws converge and a measurable map is continuous almost surely under the limit law, the mapped laws converge. Bounded compactly supported Borel pairings of point measures are measurable and continuous at measures charging no discontinuity of the test.

*Parameters and scope.* Metrizable second-countable Borel state spaces; eventual probability measures and AE-measurable processes; measurable map continuous at almost every limiting state. For compact Borel pairings retain boundedness, compact support and no mass on discontinuities.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. General probability/topology declarations. Pants deformation and support continuity remain separate geometric lemmas.
:::

:::proof "v5:ext:point-process-mapping"

Existing project constructions prove the original varying-space continuous-mapping interface and compact-vague-pairing interface; no pants decoration continuity is assumed by these generic results.

:::

:::proposition "v5:ext:poisson-calculus" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Probability.poisson_point_process_exists_proved, WP.Probability.poisson_laplace_functional_proved, WP.Probability.PoissonCluster.independent_poisson_laplace_formula")
%%%
source := { document := "paper-v5", spans := #[{ page := "171", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Actual PPP existence and Laplace calculus", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 365, endLine := 368 } }] }
%%%

*Actual PPP existence and Laplace calculus.*

There exists an actual Poisson point-process law for a locally finite regular intensity, and every such law satisfies $`\mathbb E e^{-\int h\,d\xi}=\exp[-\int(1-e^{-h})d\nu]` for a nonnegative bounded measurable compactly supported $`h`. Product laws of independent PPPs give the sum of the two exponents.

*Parameters and scope.* lcsc Hausdorff Borel space, locally finite intensity; exists theorem also has regularity; Laplace test measurable nonnegative bounded compact support. Independent cluster formula uses product probability law, not an extra independence field.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Actual probability-law construction; no geometric WP sample instance inferred.
:::

:::proof "v5:ext:poisson-calculus"

The project constructs the law by independent compact-exhaustion layers and derives the Laplace formula by simple approximation. These are existing proofs; paper-specific decorations and random surfaces still require separate realization.

:::

:::theorem "v5:ext:riesz-representation" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.signed_riesz_representation, WP.Task2.CoefficientsWindows.positive_riesz_representation")
%%%
source := { document := "paper-v5", spans := #[{ page := "240", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive and signed Riesz representation with local boundedness", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 294, endLine := 308 } }] }
%%%

*Positive and signed Riesz representation with local boundedness.*

A positive linear functional on continuous compactly supported real functions of a locally compact Hausdorff space, bounded on each fixed compact support, is integration against a unique Radon measure. A bounded real linear functional on C(K,R), for compact Hausdorff K, is represented by a unique finite signed regular measure; no positivity is required for this signed version.

*Parameters and scope.* Locally compact Hausdorff space for C\_c representation; compact Hausdorff K for bounded signed representation.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original continuous real functional on an arbitrary compact Hausdorff space has exactly one finite regular signed measure. The positive functional decomposition and uniqueness of its Jordan integral are proved.

*Literature.* Riesz–Markov–Kakutani representation; positive and signed forms must be distinguished.
:::

:::proof "v5:ext:riesz-representation"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:portmanteau" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.finite_measure_open_portmanteau")
%%%
source := { document := "paper-v5", spans := #[{ page := "240", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Portmanteau lower bound for an open set under weak convergence", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 314, endLine := 318 } }] }
%%%

*Portmanteau lower bound for an open set under weak convergence.*

For weakly convergent finite positive measures with controlled total mass, the limiting measure of an open set is at most the liminf of its prelimit masses. The paper applies a compactly supported localization on \[0,1/4) and the relatively open interval \[0,t), then lets t decrease to zero.

*Parameters and scope.* Weakly convergent finite positive measures; relatively open sets; local cutoff required for vague measures.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The open-set liminf bound holds for arbitrary weakly convergent finite measures, using convergence of total masses and the closed-set limsup bound.

*Literature.* Mathlib finite/probability-measure Portmanteau; apply localization for vague measures.
:::

:::proof "v5:ext:portmanteau"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:stone-weierstrass" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "polynomialFunctions.topologicalClosure")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform polynomial density on a compact real interval", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 523, endLine := 537 } }] }
%%%

*Uniform polynomial density on a compact real interval.*

For every continuous real function on \[0,1\] and every epsilon>0 there is a real polynomial whose uniform error is below epsilon. The same holds on any compact real interval.

*Parameters and scope.* Compact interval \[a,b\] in R; continuous real test and epsilon>0.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.

*Literature.* Mathlib uniform polynomial approximation theorem.
:::

:::proof "v5:ext:stone-weierstrass"

Independent input; no proof of the paper-specific application is asserted.

:::

:::proposition "v5:ext:margulis-cyclic-thin-components" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Local.ThinComponents.original_thin_component_cyclic_monodromy, WP.V5.Local.ThinComponents.thinDeckStabilizer_eq_primitive_zpowers")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "246", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Two-dimensional Margulis thin components [author PDF revision; no new TeX]" }] }
%%%

*Two-dimensional Margulis thin components.*

There exists $`\varepsilon_2>0` such that on every complete oriented hyperbolic surface, connected components of the $`\varepsilon_2`-thin locus have cyclic deck stabilizer. In particular, if an entire root ball lies in one thin component, every based loop contained there represents an element of one cyclic subgroup.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Discrete torsion-free Fuchsian quotient, complete metric. Paper chooses 2μ<ε₂ and e^R sinh δ\_R<sinh μ. A precise injectivity-radius versus displacement convention must be fixed.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. For the original projective quotient at displacement threshold at most 1/2, the deck stabilizer of each lifted thin component is the infinite cyclic subgroup of a primitive element. Every based loop in the same physical component has actual deck monodromy in that subgroup.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [BuserBook — Candidate reference only; exact thin-part theorem locator pending](https://doi.org/10.1007/978-0-8176-4992-0)
:::

:::proof "v5:ext:margulis-cyclic-thin-components"

Classical 2D Margulis/thick-thin theorem. The source invokes it without a citation at this point; exact supporting theorem locator remains pending.

:::

:::proposition "v5:library:upper-half-plane-metric-area" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "UpperHalfPlane.dist_eq, UpperHalfPlane.sinh_half_dist, UpperHalfPlane.volume_def")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "246", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Verified upper-half-plane distance and area formulas [author PDF revision; no new TeX]" }] }
%%%

*Verified upper-half-plane distance and area formulas.*

Mathlib implements the upper-half-plane hyperbolic metric with $$`d(z,w)=2\operatorname{arsinh}\frac{|z-w|}{2\sqrt{\Im z\Im w}},\qquad\sinh(d(z,w)/2)=\frac{|z-w|}{2\sqrt{\Im z\Im w}}` and the invariant area measure $`dx\,dy/(\Im z)^2`. These are reusable primitives for displacement and cusp-area calculations.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* z,w∈UpperHalfPlane, imaginary parts positive. This is a library match for formulas, not a formalization of Margulis geometry, quotient carriers, or the paper’s uniform primitive bound.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Exact hyperbolic metric and dxdy/y² area formulas on the actual upper-half-plane. No quotient/carrier theorem is represented by this library node.
:::

:::proof "v5:library:upper-half-plane-metric-area"

Read the declarations in the pinned local Mathlib checkout.

:::

:::proposition "v5:library:finite-inclusion-exclusion" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "Finset.indicator_biUnion_eq_sum_powerset, Finset.inclusion_exclusion_sum_biUnion")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "246", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Verified finite inclusion–exclusion primitives [author PDF revision; no new TeX]" }] }
%%%

*Verified finite inclusion–exclusion primitives.*

Finite powerset inclusion–exclusion identities for weighted finite unions are formalized in Mathlib and can support the finite alternating-sum cancellation used in factorial inversion.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Finite index sets and appropriate additive coefficient structures. A separate adaptation to random configurations and ordered factorial measures is still necessary.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Exact finite inclusion–exclusion primitives, as scoped by the Task1 library node. These alone do not prove the factorial-measure identity.
:::

:::proof "v5:library:finite-inclusion-exclusion"

Read Mathlib/Combinatorics/Enumerative/InclusionExclusion.lean; no point-process factorial inversion theorem was located.

:::

:::proposition "v5:ext:tree-fixed-subtree-helly" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Local.TreeActions.hyperbolic_product_of_disjoint_fixed, WP.V5.Local.TreeActions.finite_subtree_helly, WP.V5.Local.TreeActions.common_fixed_vertex")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "247", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Fixed subtrees and finite Helly property for tree actions [author PDF revision; no new TeX]" }] }
%%%

*Fixed subtrees and finite Helly property for tree actions.*

For an action on a tree without inversions, if two elliptic elements have disjoint fixed subtrees then their product is hyperbolic. A finite pairwise-intersecting family of nonempty subtrees has nonempty common intersection. Thus ellipticity of all generators and their pairwise products yields a common fixed vertex in the relevant Bass–Serre tree.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Finite family; tree without inversions; barycentric subdivision handles edge/vertex conventions. The common-fixed-vertex application must rule out a cyclic edge stabilizer for noncyclic H.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original tree product has an actual two-sided isometric integer axis with the asserted translation; finite fixed-subtree Helly and the common-vertex theorem use the same tree action.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:tree-fixed-subtree-helly"

Classical tree-action facts, invoked without a bibliography locator in this proof. A checked external source is still required before accepting them as deferred foundation theorems.

:::

:::proposition "v5:ext:rank-two-fuchsian-core" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "247", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Rank-two noncommuting peripheral subgroup topology [author PDF revision; no new TeX]" }] }
%%%

*Rank-two noncommuting peripheral subgroup topology.*

For two noncommuting elements $`u,v` of a torsion-free Fuchsian group, their two-generator subgroup is a free group of rank two and $`u,v` form a free basis. Its finite-type core is a pair of pants or a one-holed torus. If both basis elements are peripheral with independent homology classes, the core is a pair of pants; its third peripheral homology class is, up to signs, $`[u]+[v]`.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Actual covering surface of ⟨u,v⟩; peripheral may be cuspidal or geodesic boundary. The paper uses the homology test to show at most one of uv and uv^(−1) is peripheral.

*Formalization boundary.* Task2 BLOCKED: The actual core of the two-generated quotient has the pants or one-holed torus type. The intrinsic end catalogue consists of its original primitive geodesic boundaries and parabolic cusp classes. Word evaluation is surjective onto that same subgroup. Identify the exact peripheral integral homology classes and derive the independent images for the original designated generators. Required definitions: Identify the exact peripheral integral homology classes and derive the independent images for the original designated generators.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:rank-two-fuchsian-core"

Classical subgroup/core classification and surface homology are used inside W.2. The tuple support contradiction itself remains the paper’s proof. No exact literature theorem locator is supplied in the source, so external acceptance remains pending.

:::

:::proposition "v5:library:countable-trajectory-measure" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "ProbabilityTheory.Kernel.trajMeasure, MeasureTheory.IsProjectiveLimit.unique")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "252", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Verified countable trajectory measure and projective uniqueness [author PDF revision; no new TeX]" }] }
%%%

*Verified countable trajectory measure and projective uniqueness.*

Given an initial probability measure and a sequence of Markov kernels depending measurably on the finite past, Mathlib constructs the probability law of the entire countable trajectory. Projective finite-measure limits, when they exist, are unique.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Kernel (Π i≤n, X\_i) X\_(n+1); initial probability, each transition Markov. To apply to the consistent window laws one must construct suitable kernels/standard-Borel configuration encodings.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Exact countable Markov trajectory law and finite-measure projective uniqueness. Standard-Borel window kernels and their group support remain a separate paper construction.
:::

:::proof "v5:library:countable-trajectory-measure"

Read the exact trajectory-measure definition and projective uniqueness theorem. This is usable library infrastructure, not a verified realization of the paper’s random subgroup.

:::

:::proposition "v5:ext:abert-biringer-irs-unimodular" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:eq:local-mass-transport")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "252", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Invariant random subgroups give unimodular quotient manifolds [author PDF revision; no new TeX]" }] }
%%%

*Invariant random subgroups give unimodular quotient manifolds.*

Let a unimodular Lie group $`G` act isometrically and transitively on a connected complete Riemannian manifold $`X` with compact stabilizers. A conjugation-invariant probability law on closed subgroups, supported on subgroups acting freely and properly discontinuously on $`X`, pushes forward by $`H\mapsto(H\backslash X,[o])` to a unimodular random manifold law. Apply this with $`G=\operatorname{PSL}_2(\mathbb R)` and $`X=\mathbb H^2`.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Only the forward implication of Proposition 2.9 is required. Its converse/homeomorphism needs additional full-isometry-group hypotheses, not used here.

*Formalization boundary.* Task2 BLOCKED: Actual doubly pointed Borel isometry-class space for hyperbolic manifolds Borel same-area integration kernel and flip on that space Smooth-manifold versus measured-GHP Borel identification Cannot infer full-isometry bijection from PSL-only forward Proposition 2.9 Actual Target propositions and conditional ordinary compatibility are not theorem inhabitants or a shared WP measure realization.

*Literature.* [AbertBiringer — Proposition 2.9; Definition 1.1](https://arxiv.org/html/1606.03360v6#S2.SS2)
:::

:::proof "v5:ext:abert-biringer-irs-unimodular"

Verified directly against Abért–Biringer arXiv:1606.03360v6 Proposition 2.9. The proof is external; the paper separately proves the limiting law is an IRS.

:::

:::proposition "v5:library:dini-monotone-uniform-convergence" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "Monotone.tendstoUniformlyOn_of_forall_tendsto")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "254", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Verified Dini monotone convergence on compact sets [author PDF revision; no new TeX]" }] }
%%%

*Verified Dini monotone convergence on compact sets.*

If continuous real-valued functions $`F_n` on a compact set increase pointwise to a continuous $`F`, then $`F_n\to F` uniformly on that set.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* All F\_n and F continuous on the same compact set; monotonicity pointwise in n; pointwise convergence everywhere. The cap-series application is on a fixed compact boundary-length interval.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Exact Dini theorem on compact sets. It does not verify the actual cap-series continuity or critical convergence hypotheses.
:::

:::proof "v5:library:dini-monotone-uniform-convergence"

Direct exact match in Mathlib/Topology/UniformSpace/Dini.lean.

:::

:::proposition "v5:ext:standard-cusp-tails" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.Geometry.HyperbolicCusps.actual_wide_cusp_period_injective, WP.Geometry.HyperbolicCusps.actual_distinct_wide_cusp_disjoint, WP.Geometry.HyperbolicCusps.actual_standard_cusp_tail_area, WP.Geometry.HyperbolicCusps.actual_finite_area_cusp_occupation, WP.Geometry.HyperbolicCusps.actual_cusp_occupation_iff_primitive_sinh, WP.Geometry.HyperbolicCusps.primitive_short_parabolic_iff_short_parabolic, WP.V5.Local.BallBorel.actual_rooted_cusp_occupation_iff_borel, WP.V5.Local.BallBorel.measurableSet_shortParabolicRootEvent")
%%%
source := { document := "paper-v5-author-W-2026-11-15", spans := #[{ page := "255", pdf := some { path := "source/paper_v5_new.pdf" }, citation := "Source convention or proof step — Disjoint standard small horocusps and their displacement test [author PDF revision; no new TeX]" }] }
%%%

*Disjoint standard small horocusps and their displacement test.*

On a complete oriented hyperbolic surface, cusp tails bounded by standard horocycles of circumference $`0<b\le2` are embedded and pairwise disjoint. Each has area $`b`. A point is in such an open tail exactly when some primitive parabolic deck element $`p` satisfies $`2\sinh(d(o,po)/2)<b`.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Primitive parabolic, both orientations identified as the same cusp; b is circumference. The exact universal cutoff 2 must be justified, not replaced by an arbitrary unspecified Margulis cutoff.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. For every original complete free discrete hyperbolic quotient and every 0<b≤2 the width-one standard cusp periods are embedded and pairwise disjoint on the same quotient. Each has literal area b without a finite-total-area assumption. The open-tail occupation event is the exact strict test 2 sinh(d/2)<b on the actual primitive parabolic deck group and is Borel.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:standard-cusp-tails"

The local paper asserts this standard cusp geometry. Explicit area and parabolic displacement follow from the upper-half-plane model, but the sharp embedding/disjointness range requires an independently checked cusp-collar source.

:::

:::proposition "v5:ext:finite-covolume-subgroup-index" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Local.CosetUnfolding.actual_area_ne_zero, WP.V5.Local.CosetUnfolding.actual_subgroup_area_tsum, WP.V5.Local.CosetUnfolding.actual_subgroup_area_index, WP.V5.Local.CosetUnfolding.finiteIndex_of_finite_area, WP.Geometry.HyperbolicDirichlet.cofinite_deck_finitelyGenerated, WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated")
%%%
source := { document := "paper-v5", spans := #[{ page := "254", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite-area subgroup covolume and finite generation", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 50, endLine := 57 } }] }
%%%

*Finite-area subgroup covolume and finite generation.*

For a discrete torsion-free $`\Gamma<\operatorname{PSL}_2(\mathbb R)` of finite covolume and a cofinite subgroup $`H<\Gamma`, $`[\Gamma:H]` is finite and $`\operatorname{covol}(H)=[\Gamma:H]\operatorname{covol}(\Gamma)`. Every finite-area complete oriented hyperbolic surface has finitely generated fundamental group.

*Parameters and scope.* Both groups are actual discrete Fuchsian groups; finite covolume means actual Haar/area quotient measure. Parent group finite-area in the prelimit application.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial proof depended on unproved inputs. The actual deck-coset partition computes the exact physical area over every coset, including infinite index. A finite-area subgroup has finite index since the original Dirichlet area is positive. Its finite index multiplies the original area exactly. The finite original Dirichlet comparisons generate the finite-area deck group. Only the ordinary registered coherent lift is used to transport finite generation to PSL.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:finite-covolume-subgroup-index"

Standard covering degree/covolume and finite-area surface structure results; source provides no precise external locator, so this package remains verification-pending.

:::

:::proposition "v5:ext:uniformization-simply-connected" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "255", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniformization of a simply connected noncompact Riemann surface", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 123, endLine := 124 } }] }
%%%

*Uniformization of a simply connected noncompact Riemann surface.*

Every connected simply connected noncompact Riemann surface is biholomorphic to exactly one of $`\mathbb C` and $`\mathbb D`; only the disc has a finite positive Green function.

*Parameters and scope.* Connected simply connected Riemann surface, noncompact. No claim that a chosen complete hyperbolic metric fills smoothly as the same metric.

*Formalization boundary.* Task2 BLOCKED: The genuine complex-manifold uniformization and nonisomorphism of plane/disc are now compiled statement skeletons. The source node also includes the finite-positive-Green type criterion; that component and the actual WP filling identification remain unavailable. A complete Riemann-surface model of the actual cusp-filled limit, a conformal equivalence to the standard plane/disc and a Green/capacity type predicate are missing. Topological genus-zero homeomorphisms are not conformal uniformization. Required definition: A complete Riemann-surface model of the actual cusp-filled limit, a conformal equivalence to the standard plane/disc and a Green/capacity type predicate are missing. Topological genus-zero homeomorphisms are not conformal uniformization.

*Literature.* [Grigoryan — Introduction uniformization paragraph; Theorem5.1(8)](https://www.math.uni-bielefeld.de/~grigor/recor.pdf)
:::

:::proof "v5:ext:uniformization-simply-connected"

Classical uniformization and the type criterion. Grigor’yan introduction records the trichotomy; Theorem 5.1(8) supplies the Green/type identification.

:::

:::proposition "v5:ext:gauss-bonnet" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Stage1.CoreDoubleSeam.original_bordered_gauss_bonnet, WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_genus_cusps") (uses := "v5:def:surface-area")
%%%
source := { document := "paper-v5", spans := #[{ page := "255", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Gauss–Bonnet for finite-type hyperbolic surfaces with geodesic boundary", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 149, endLine := 150 } }] }
%%%

*Gauss–Bonnet for finite-type hyperbolic surfaces with geodesic boundary.*

If $`Y` is an oriented finite-area hyperbolic surface of genus $`h` with $`a` cusps and $`k` geodesic boundary components, then $$`A(Y)=-2\pi\chi(Y)=2\pi(2h-2+a+k).` Thus $`A_{g,n}=2\pi(2g-2+n)` for cusp-only finite surfaces, and a planar $`k`-cusp one-boundary cap has area $`2\pi(k-1)`.

*Parameters and scope.* Actual complete curvature −1 metric, geodesic boundary, inherited standard cusp ends; finite topological type and finite area. No corner or nongeodesic boundary contribution in this specialization.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The area of the original finite-area bordered convex quotient is its actual Gauss–Bonnet value. The genus is intrinsic to its geometric cut, the cusp number counts its real parabolic classes and the boundary number counts its projected geodesic circles. The complete cusp-only formula is independently available on the actual complete quotient.

*Literature.* [BuserBook — Hyperbolic-surface Gauss–Bonnet specialization; exact theorem/page verification pending](https://doi.org/10.1007/978-0-8176-4992-0)
:::

:::proof "v5:ext:gauss-bonnet"

Classical Gauss–Bonnet, truncating cusp ends and sending the horocycle contribution to zero. This is an external geometric identity, not a paper-specific postulate.

:::

:::proposition "v5:library:divergence-stokes-infrastructure" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "256", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Divergence theorem for the hull/funnel area estimate", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 235, endLine := 243 } }] }
%%%

*Divergence theorem for the hull/funnel area estimate.*

For a compact smooth domain in an oriented Riemannian surface and a bounded piecewise smooth vector field, the integral of its divergence equals the outward boundary flux, including approximation across a zero-trace convex-core interface. In a hyperbolic funnel $`\tanh t\,\partial_t` has divergence one, norm at most one and zero waist trace.

*Parameters and scope.* Apply on the lift of the original precompact domain; inherited cusp ends are truncated with vanishing added flux if needed. The field is extended by zero on the convex core.

*Formalization boundary.* Task2 BLOCKED: The target includes the actual bounded funnel field across a zero-trace convex-core interface and original-domain divergence/flux. No exact generic manifold Stokes implementation plus that application was located. The actual surface Laplace–Beltrami/Dirichlet Green kernel, smooth precompact domains and boundary flux/coarea are not represented on the same quotient metric-area manifold. An arbitrary positive function or numerical superlevel model is not the target. Required definition: The actual surface Laplace–Beltrami/Dirichlet Green kernel, smooth precompact domains and boundary flux/coarea are not represented on the same quotient metric-area manifold. An arbitrary positive function or numerical superlevel model is not the target.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:library:divergence-stokes-infrastructure"

Classical divergence theorem plus explicit funnel calculation. Exact current Mathlib manifold/divergence theorem and a checked source for the piecewise application have not been identified.

:::

:::proposition "v5:ext:green-flux-coarea" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "257", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical continuum Green-level differential inequality", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 297, endLine := 311 } }] }
%%%

*Classical continuum Green-level differential inequality.*

For a smooth connected precompact domain and a unit-source positive Dirichlet Green function, positive superlevels are connected and contain the pole. At regular levels $`t`, unit flux and coarea yield $`\int_{G=t}|\nabla G|=1` and $`-v'(t)=\int_{G=t}|\nabla G|^{-1}\ge\ell(\partial\{G>t\})^2`. The identities extend in the coarea sense across critical values.

*Parameters and scope.* Metric smooth; Green normalization Δ=−div∇, ΔG=δ\_o. Regular levels in the identities, almost-everywhere differential inequality; unit flux fixes the constant.

*Formalization boundary.* Task2 BLOCKED: A unit-pole Green function and its regular-level normal flux/coarea on the actual manifold are not defined; arbitrary differentiable functions would lose the exact source conditions. The actual surface Laplace–Beltrami/Dirichlet Green kernel, smooth precompact domains and boundary flux/coarea are not represented on the same quotient metric-area manifold. An arbitrary positive function or numerical superlevel model is not the target. Required definition: The actual surface Laplace–Beltrami/Dirichlet Green kernel, smooth precompact domains and boundary flux/coarea are not represented on the same quotient metric-area manifold. An arbitrary positive function or numerical superlevel model is not the target.

*Literature.* [DelmotteRau — Published §1.2; arXiv0903.3892v2 §1.3, Theorem 1.3 and proof](https://arxiv.org/html/0903.3892v2#S1.SS3)
:::

:::proof "v5:ext:green-flux-coarea"

Classical maximum principle, flux, coarea and Cauchy–Schwarz. Verified Delmotte–Rau published §1.2 equals preprint arXiv0903.3892v2 §1.3 Theorem 1.3 and its proof.

:::

:::proposition "v5:ext:green-potential-theory" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "257", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Green exhaustion, Harnack alternative, and Brownian transience", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 322, endLine := 329 } }] }
%%%

*Green exhaustion, Harnack alternative, and Brownian transience.*

Dirichlet Green kernels on a smooth connected exhaustion increase to the minimal kernel, either finite off the diagonal or identically infinite there. On a connected Riemannian manifold, transience is equivalent to finiteness of this kernel and to positive capacity of a compact set. A complete hyperbolic surface is stochastically complete by the volume criterion.

*Parameters and scope.* Green sign/source conventions must be translated. Hyperbolic ball volume is at most the plane’s, so the volume nonexplosion criterion applies.

*Formalization boundary.* Task2 BLOCKED: The minimal Green kernel, capacities and Brownian lifetime/recurrence need an actual common Riemannian manifold model; the checked Grigoryan statements cannot yet be instantiated. Brownian motion of the original complete quotient hyperbolic metric, its lifetime and recurrence/transience, the cusp-filled Riemann surface and the conformal/time-change identifications are not defined jointly. Real-valued Brownian motion is insufficient. Required definition: Brownian motion of the original complete quotient hyperbolic metric, its lifetime and recurrence/transience, the cusp-filled Riemann surface and the conformal/time-change identifications are not defined jointly. Real-valued Brownian motion is insufficient.

*Literature.* [Grigoryan — §§4.1–4.2; Theorem5.1(1),(4),(6); Theorem9.1](https://www.math.uni-bielefeld.de/~grigor/recor.pdf)
:::

:::proof "v5:ext:green-potential-theory"

Grigor’yan §4.1 gives Harnack, §4.2 gives exhaustion; Theorem 5.1(1),(4),(6) gives the criterion; Theorem 9.1 gives nonexplosion.

:::

:::proposition "v5:ext:polar-points-conformal-capacity" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "257", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Polar cusp centers and conformal invariance of the capacity dichotomy", text := some { path := "source/arxiv-v5/appU-conformal-phase.tex", startLine := 331, endLine := 342 } }] }
%%%

*Polar cusp centers and conformal invariance of the capacity dichotomy.*

Points on a smooth Riemannian surface have zero capacity and are polar; a countable closed discrete union is polar. Removing or adding such isolated points preserves the capacity recurrence/transience dichotomy. In dimension two the Dirichlet integral and compact-set capacity are conformally invariant; Brownian paths for conformal metrics are related by time change, with nonexplosion checked separately where path recurrence is asserted.

*Parameters and scope.* Dimension two; countable closed discrete puncture set; smooth conformal metrics off it. Recurrence/time-change conclusions require suitable lifetime control, not only formal local conformality.

*Formalization boundary.* Task2 BLOCKED: Surface capacity, polar subsets, conformal changes and Brownian time-change/lifetime are not represented. Exact source/applicability verification also remains pending from Task1. Brownian motion of the original complete quotient hyperbolic metric, its lifetime and recurrence/transience, the cusp-filled Riemann surface and the conformal/time-change identifications are not defined jointly. Real-valued Brownian motion is insufficient. Required definition: Brownian motion of the original complete quotient hyperbolic metric, its lifetime and recurrence/transience, the cusp-filled Riemann surface and the conformal/time-change identifications are not defined jointly. Real-valued Brownian motion is insufficient.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [Grigoryan — Theorem5.1 verifies the capacity criterion only; exact polar-removal/conformal-time-change locator pending](https://www.math.uni-bielefeld.de/~grigor/recor.pdf)
:::

:::proof "v5:ext:polar-points-conformal-capacity"

The paper cites Grigor’yan generally. Theorem 5.1 verifies the capacity/transience part, but a precise literature locator for the polar-set removal and time-change clauses has not yet been independently located.

:::

:::lemma_ "v5:eq:bp-tree-coefficient" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.BC.tree_coefficient_asymptotic_and_uniform_bound, WP.V5.Brownian.coefficientConstant, WP.V5.Brownian.BC.SpineTypeDomination.Fcrit_uniform_bounds, WP.V5.Brownian.BC.SpineTypeDomination.H_linear_boundary_bounds") (uses := "v5:def:bp-tree-laws")
%%%
source := { document := "paper-v5", spans := #[{ page := "258", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:bp-tree-coefficient", citation := "Y.1 — BC coefficient asymptotics and uniform size bound", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 47, endLine := 56 } }] }
%%%

*Y.1 — BC coefficient asymptotics and uniform size bound.*

For every fixed $`0\le\theta<\pi`, $$`\frac{\xi_*^Na_N(\theta)}{H(\theta)}\sim c_*N^{-3/2},\quad c_*=\frac{j_{0,1}}{2\sqrt2\,\pi^{5/2}}.` Uniformly in the incoming angle, $`\sup_\theta\mathbb P_\theta(|T|=m)\le C m^{-3/2}`. Also $`F_*` is bounded above and below by positive constants and $`H(\theta)\asymp\pi-\theta`.

*Parameters and scope.* Coefficient asymptotics are pointwise in θ, not uniform in θ. C is independent of m and angle; positive comparability constants hold over \[0,π). Match the BC total-leaf convention by the nonroot shift N=n−1.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. Actual finite angle-cell coefficient and normalized critical measure. The pointwise coefficient limit retains its incoming-type quantifier; the size bound uses total leaves = nonroot leaves + 1. Full Fcrit positivity/bounds and H endpoint comparability have separate genuine proofs. The only admitted proof dependency of this complete source row is the registered ordinary singular-inverse-composition theorem. The six original analytic heads are now independently proved with standard axioms only; the Y.1 proof still has exactly its one registered ordinary FS dependency.

*Literature.* [BC — Lemma 6, (28), (31), critical F discussion before (28)](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:eq:bp-tree-coefficient"

External BC Lemma 6, (28), (31), together with the displayed critical F bounds. These do not themselves prove growing-prefix convergence.

:::

:::definition "v5:eq:bp-spine-split" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.BC.actual_oriented_spine_split_rectangle, WP.V5.Brownian.BC.actual_oriented_spine_split_mass, WP.V5.Brownian.BC.actualSpineContinuation_apply_of_valid, WP.V5.Brownian.BC.actual_strict_spine_head_and_continuation_law") (uses := "v5:def:bp-tree-laws")
%%%
source := { document := "paper-v5", spans := #[{ page := "258", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:bp-spine-split", citation := "Y.2 — Oriented infinite-spine split density", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 56, endLine := 64 } }] }
%%%

*Y.2 — Oriented infinite-spine split density.*

Given incoming type $`\theta`, an oriented split with finite-child angle $`a` and infinite-child angle $`b` has density $$`\mathbf1_{\{\theta<a+b<\pi\}}\frac{F_*(a)H(b)}{H(\theta)}\,da\,db.` There are two orientations. Given the split, the finite child has law $`\mathbb P_a`, independently of the infinite child.

*Parameters and scope.* a,b≥0 and a+b<π; this is one orientation, so the complete transition has both. The right density is not a probability density on one orientation alone.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The original oriented BC angle and child split rectangle formula is proved for the actual spine law, with each orientation mass exactly one half. Conditionally on the original head split, the subsequent actual strict spine law is the kernel at the infinite-child angle. Previously registered BC source inputs remain.

*Literature.* [BC — Theorem 9, Figure 24; equation (33) for normalization](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:eq:bp-spine-split"

BC Theorem 9/Figure 24 gives the actual infinite-law Markov property, allowing finite side-tree density cancellation.

:::

:::definition "v5:def:bp-spine-kernel" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.spineTransitionDensity, WP.V5.Brownian.stationaryTypeDensity, WP.V5.Brownian.spineTransitionMeasure, WP.V5.Brownian.stationaryTypeMeasure, WP.V5.Brownian.SpineKernel.measurable_spineTransitionDensity, WP.V5.Brownian.SpineKernel.measurable_spineTransitionMeasure, WP.V5.Brownian.SpineKernel.actualSpineKernel, WP.V5.Brownian.SpineKernel.actualSpineKernel_markov, WP.V5.Brownian.SpineKernel.actualStationaryMeasure, WP.V5.Brownian.SpineKernel.actualStationaryMeasure_probability, WP.V5.Brownian.SpineKernel.actualSpineKernel_invariant, WP.V5.Brownian.SpineKernel.actualSpineKernel_map, WP.V5.Brownian.SpineKernel.actualStationaryMeasure_map, WP.V5.Brownian.SpineKernel.actualSpineKernel_unique") (uses := "v5:def:bp-tree-laws")
%%%
source := { document := "paper-v5", spans := #[{ page := "259", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Spine transition operator and stationary type density", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 123, endLine := 129 } }] }
%%%

*Spine transition operator and stationary type density.*

The transition kernel and invariant probability density of the spine-angle chain are $$`p(\theta,b)=\frac{2H(b)}{H(\theta)}\int_{\max(0,\theta-b)}^{\pi-b}F_*(a)\,da,\qquad \nu(b)=\frac{H(b)H^\prime(\pi-b)}{\cos j_{0,1}}.`

*Parameters and scope.* θ,b in \[0,π); p includes both orientations. ν≥0 and integrates to one; cos(j01)<0 and H′≤0 make its sign positive.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The literal printed p and nu define the same actual measurable Markov endokernel on the original SpineType, including zero, and its invariant probability. Exact real projection and uniqueness are proved with standard axioms only. No infinite trajectory or BC forest law is constructed by this definition. The separate actual BC terminal/power dictionary remains an own adapter before any whole geometric terminal-law result is certified.

*Literature.* [BC — Proposition 11 and proof, equation (33)](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:def:bp-spine-kernel" (uses := "v5:eq:bp-spine-split")

Integrate the oriented split over the finite-child angle; BC Proposition 11 establishes the invariant probability density.

:::

:::lemma_ "v5:ext:bp-bessel-input" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.J0, WP.V5.Brownian.J1, WP.V5.Brownian.H, WP.V5.Brownian.bessel_endpoint_inputs") (uses := "v5:def:bp-tree-laws")
%%%
source := { document := "paper-v5", spans := #[{ page := "259", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Bessel facts at the first J0 zero", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 130, endLine := 138 } }] }
%%%

*Bessel facts at the first J0 zero.*

$`J_0^\prime=-J_1`; the first positive zero $`j_{0,1}` is simple, $`J_0>0` before it, $`J_1>0` on $`(0,j_{0,1}]`, and $`J_1(t)\sim t/2` at zero. Hence $`H(\theta)\asymp\pi-\theta` and $`|H^\prime(\pi-b)|\asymp\pi-b` on $`[0,\pi)`.

*Parameters and scope.* Real Bessel functions with the normalization H(θ)=J0(j01 θ/π). Comparison constants are positive absolute constants.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Complete original actual real-Bessel endpoint input, including the all-real derivative, first-zero simplicity/positivity, origin asymptotic and both H/Hprime comparisons, is proved with standard axioms only. No actual infinite trajectory or geometric law is supplied by this analytic result.

*Literature.* [BC — Lemma 6; Proposition 11 and critical-function formulas](https://arxiv.org/abs/2508.18792v1) [NIST DLMF — 10.6.3 (J0 derivative), 10.2.2 (series), 10.21(i) (positive-zero simplicity and interlacing)](https://dlmf.nist.gov/10.21#i)
:::

:::proof "v5:ext:bp-bessel-input"

DLMF 10.6.3 gives J0′=−J1; 10.2.2 gives the origin series; 10.21(i) gives positive-zero simplicity and interlacing, whence J1 stays positive up to j01 and J0 stays positive before j01. These yield the source’s endpoint comparisons on the compact closed interval after continuous endpoint extension.

:::

:::theorem "v5:ext:bc-branching-leaf" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "260", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Actual BC finite-tree Boltzmann branching and ordinary/root-blob ingredients", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 38, endLine := 64 } }, { citation := "Source convention or proof step — Actual BC finite-tree Boltzmann branching and ordinary/root-blob ingredients", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 255, endLine := 271 } }] }
%%%

*Actual BC finite-tree Boltzmann branching and ordinary/root-blob ingredients.*

The ordinary critical continuous-angle tree law $`\mathbb P_\theta` is the normalized disjoint union of full ordered binary-tree angle cells, with Boltzmann factor $`\xi_*^N/F_*(\theta)` on a cell having N nonroot leaves. Its tip has mass $`\xi_*/F_*(\theta)`; at a branch, child types $`a,b` have density $`\mathbf1_{\{\theta<a+b<\pi\}}F_*(a)F_*(b)/F_*(\theta)\,da\,db`, and conditioned on these types the children are independent ordinary trees. Conditioning on N gives the actual leaf-count-conditioned law. BC Proposition 14 gives critical ordinary offspring with exponential moments; Proposition 21’s proof identifies ordinary black-root descendants with $`\mathbb P_{\pi/2}`. Lemma 23 and Corollary 22 give the special root-blob law and bounded bias $`(\deg-2+\mathbf1_{\rm red})/\deg`.

*Parameters and scope.* Each cited ingredient retains its original law. Theorem 34 compares each fixed radius; it does not permit radii growing with n. The supplied ordinary root has no special-root modification.

*Formalization boundary.* Task2 BLOCKED: Branch disintegration/conditional independence and ordinary/root-blob Red/Blob laws are missing; no new growing RN result is moved into this external input.

*Literature.* [BC — Sections 4.3–5, (18),(22),(30); Proposition 14; Proposition 21 and proof; Corollary 22; Lemma 23](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bc-branching-leaf"

BC Sections 4.3–5 define actual finite angle-cell measures and ordinary Boltzmann laws; factorization at the first branch gives the explicit ordinary kernel (30). Proposition 14 and the monotype/blob identifications establish the offspring and special-root facts. This external node supplies only established tree/branching facts: it contains neither the new marked-prefix likelihood nor a growing-prefix or growing-ball coupling.

:::

:::theorem "v5:ext:bp-bc-spine-variance" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:def:bp-spine-labels")
%%%
source := { document := "paper-v5", spans := #[{ page := "260", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — BC recurrence and asymptotic variance of spine labels", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 200, endLine := 202 } }] }
%%%

*BC recurrence and asymptotic variance of spine labels.*

BC Proposition 29 proves that its spine labels under $`\mathbb P_0^\infty` are recurrent with $`\liminf L_k=-\infty`, $`\limsup L_k=+\infty`, and $`\operatorname{Var}(L_k)\sim \lambda^2 k`, where $`\lambda^2=8\pi^2J_1(j_{0,1})/(3j_{0,1}|\cos j_{0,1}|)`.

*Parameters and scope.* BC’s initial type zero and label normalization. This is a recurrence/variance statement, not the paper’s functional convergence for every fixed initial type.

*Formalization boundary.* Task2 BLOCKED: Literal density functions are available, but not the actual measurable spine/sibling trajectory law. Corrector, conditional mean, stationary increments and varying terminal distributions cannot be substituted by assumed functions or a new FCLT field.

*Literature.* [BC — Proposition 29](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bp-bc-spine-variance"

Background comparison only: the explicit value is not needed in the Appendix Y proof.

:::

:::theorem "v5:ext:bp-ergodic-theorem" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.Classical.stationary_ergodic_scaled_average, WP.Probability.SpineClassical.stationary_ergodic_one_based_floor_average, WP.V5.Brownian.BC.StationaryBracket.range_scaled_average, WP.V5.Brownian.BC.StationaryBracket.actual_optional_bracket_ae")
%%%
source := { document := "paper-v5", spans := #[{ page := "260", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Pointwise ergodic theorem for stationary integrable sequences", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 225, endLine := 227 } }] }
%%%

*Pointwise ergodic theorem for stationary integrable sequences.*

For a stationary ergodic integrable sequence $`Y_i`, $`h^{-1}\sum_{i=1}^{\lfloor ht\rfloor}Y_i\to t\mathbb E Y_1` almost surely for each fixed $`t\ge0`. Apply this with $`Y_i=D_i^2`.

*Parameters and scope.* Integrability is E|Y1|<∞. Stationary ergodicity must already have been established for the actual corrected chain; it cannot be moved into the conclusion.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original one-based ergodic average with floor(ht) and h inverse converges almost surely for an arbitrary signed integrable observable and each t at least zero. The definition and result from the old Lean declaration are preserved, and the original Y.2 optional bracket is obtained without any admitted dependency.

*Literature.* Birkhoff pointwise ergodic theorem — Unnumbered invocation in appS:225–227
:::

:::proof "v5:ext:bp-ergodic-theorem"

Birkhoff pointwise ergodic theorem, an external classical input. The v5 proof gives no bibliography or theorem number; exact textbook locator remains to be recorded. Mathlib has mean ergodic/Birkhoff sums but no full pointwise result was found by the focused search.

:::

:::theorem "v5:ext:bp-martingale-fclt" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "260", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Whitt optional-quadratic-variation martingale FCLT", text := some { path := "source/arxiv-v5/appS-brownian-prefix.tex", startLine := 226, endLine := 236 } }] }
%%%

*Whitt optional-quadratic-variation martingale FCLT.*

Let $`M_n` be real local martingales with càdlàg paths, $`M_n(0)=0`. If, for every $`T>0`, the expected maximal jump on $`[0,T]` tends to zero, and for every $`t>0` the optional quadratic variation $`[M_n](t)` converges in distribution to $`\tau^2t`, then $`M_n\Longrightarrow\tau B` in the Skorokhod $`J_1` topology.

*Parameters and scope.* One-dimensional specialization of Whitt Theorem 2.1(i); τ²≥0. The paper independently establishes strict positivity. The optional, rather than predictable, quadratic variation is used.

*Formalization boundary.* Task2 BLOCKED: Mathlib Brownian and martingale basics do not supply a genuine cadlag/J1 state space, continuous-time local martingales and optional quadratic variation with Whitt maximum-jump conditions.

*Literature.* [WhittFCLT — Theorem 2.1(i), equations (1)–(3),(7)–(8)](https://arxiv.org/html/0712.1929v2)
:::

:::proof "v5:ext:bp-martingale-fclt"

External invariance principle. The paper must still construct its actual martingale and check all hypotheses. Primary statement checked online.

:::

:::lemma_ "v5:ext:bp-maximal-coupling" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.Classical.maximal_coupling, WP.V5.Brownian.Classical.totalVariationDistance")
%%%
source := { document := "paper-v5", spans := #[{ page := "262", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Maximal coupling for standard Borel probability laws", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 27, endLine := 39 } }] }
%%%

*Maximal coupling for standard Borel probability laws.*

For probability laws $`\mu,\nu` on a standard Borel space, there is a coupling $`(X,Y)` with $`\mathbb P(X\ne Y)=d_{\rm TV}(\mu,\nu)`, using the supremum-of-event-differences convention. Therefore TV control of actual prefix, root-decoration or smooth-ball laws yields an exact-equality coupling with the same failure bound.

*Parameters and scope.* Prefix/decoration state spaces must be measurably realized as standard Borel spaces (countable shape union of finite-dimensional angle/root cells, with cemetery). The smooth-ball law must use a measurable state-space encoding. A mere abstract TV number is not a constructed coupling.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The actual standard Borel maximal coupling has the original exact marginals and mismatch equal to sup-events total variation. The common Radon–Nikodym density and the disjoint residual parts give the probability measure on the original product.

*Literature.* Maximal coupling theorem — Implicit appSa:27–39 and appSb:63–67
:::

:::proof "v5:ext:bp-maximal-coupling"

Classical common-part/maximal coupling theorem: sample the common overlap first, then the two residual laws. The paper uses it implicitly in passing from TV estimates to coupled objects. No exact textbook locator is provided by v5; the mathematical statement is recorded explicitly.

:::

:::lemma_ "v5:ext:bp-cactus-gluing" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:def:bp-spine-labels")
%%%
source := { document := "paper-v5", spans := #[{ page := "262", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — BC cactus distance bound and local gluing", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 52, endLine := 66 } }] }
%%%

*BC cactus distance bound and local gluing.*

For BC’s signed-distance label $`h`, normalized by $`h(x)=0`, $`h` is 1-Lipschitz. If a tree edge $`e` separates the triangles containing $`o` and $`y`, then $$`d(o,y)\ge(h(o)-\ell(e)/2)_++(h(y)-\ell(e)/2)_+.` A pruned tree whose separating spine labels fall sufficiently low determines the corresponding smooth hyperbolic neighborhood.

*Parameters and scope.* This concerns the actual BC glued surface, its signed labels and separating triangles. On each edge midpoint h(x\_e)=ℓ(e)/2. Local gluing requires the actual continuous angle/length data.

*Formalization boundary.* Task2 BLOCKED: No actual BC ideal-triangle Glue with separating tree edges, signed-distance labels and a measurable finite-decoration path inside the same surface.

*Literature.* [BC — Section 7.1; Lemma 32 (hyperbolic cactus bound), Lemma 33 (continuity of gluing)](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bp-cactus-gluing"

BC Section 7.1, Lemmas 32–33. The growing radius and choice of a negative separating edge are new applications, not contained in a fixed-radius continuity assertion.

:::

:::lemma_ "v5:ext:bp-brownian-minimum" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.Classical.brownian_minimum_reflection, WP.Probability.BrownianReflection.minimum_reflection")
%%%
source := { document := "paper-v5", spans := #[{ page := "262", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Reflection-principle bound for Brownian minima", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 68, endLine := 75 } }] }
%%%

*Reflection-principle bound for Brownian minima.*

For standard Brownian motion $`B` and $`a\ge0`, $$`\mathbb P(\min_{0\le t\le1}B_t\ge-a)=2\Phi(a)-1\le\sqrt{2/\pi}\,a.` The minimum functional is continuous at continuous paths for the Skorokhod $`J_1` topology.

*Parameters and scope.* Φ is the standard normal distribution function; the bound is used with a=6α/(τ√δ). Continuous mapping is applied only because the limiting path is continuous.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing exact Brownian minimum theorem is proved by first dyadic crossings, Brownian continuity and the Gaussian endpoint law. The precise original lower-bound event and the linear density coefficient sqrt(2/π) are retained. Its type is unchanged and its axiom closure is standard-only.

*Literature.* Reflection principle and continuous mapping theorem — Unnumbered invocation appSa:68–75
:::

:::proof "v5:ext:bp-brownian-minimum"

Classical reflection principle plus the standard J1-to-uniform property at continuous paths. The source provides no exact theorem citation; external documentation should retain this named locator gap rather than assuming a stock Mathlib reflection theorem.

:::

:::lemma_ "v5:ext:bp-unit-cusp-collar" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.Geometry.HyperbolicCusps.actual_complete_unit_cusp_charts, WP.Geometry.HyperbolicCusps.actual_complete_unit_cusp_projection_area")
%%%
source := { document := "paper-v5", spans := #[{ page := "262", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Embedded disjoint unit cusp neighborhoods", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 94, endLine := 97 } }] }
%%%

*Embedded disjoint unit cusp neighborhoods.*

The length-one horocycle neighborhoods used in the paper are embedded and pairwise disjoint on the complete hyperbolic surfaces in question.

*Parameters and scope.* Both finite WP spheres and the infinite BC surface; use their actual complete hyperbolic structures. Exact width/horocycle normalization must be preserved.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Every original primitive parabolic class on one actual oriented torsion-free complete hyperbolic quotient has a period-one signed frame whose open tail is embedded. Distinct actual classes have disjoint tails. The assertion applies simultaneously to finite-area and infinite-area quotients. The projected measure identity uses these very charts.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Unspecified cusp collar theorem — appSa:96–97
:::

:::proof "v5:ext:bp-unit-cusp-collar"

The source invokes the usual cusp collar theorem without giving a reference or numbered statement. A precise independent source and applicability to this infinite surface still require verification; no external axiom is introduced here.

:::

:::theorem "v5:ext:bp-bc-finite-metric" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "263", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — BC finite Brownian-sphere metric coding and horocycle nets", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 129, endLine := 160 } }] }
%%%

*BC finite Brownian-sphere metric coding and horocycle nets.*

BC Section 8.5, (67), permits a subsequence Skorokhod coupling with uniformly convergent contour/proxy pseudometrics; Section 8.6 identifies the limiting pseudometric as $`c_{\rm WP}D^*` with $`c_{\rm WP}=c_2/2`. BC Proposition 39 gives a horocycle net of mesh $`O(n^{-1/4}\log^2n)` in the trimmed rescaled surface, and (72) makes the origin horocycle $`o(n^{1/4})`-close to one of the first n.

*Parameters and scope.* BC Theorem 2 gives trimmed GH and full-area GP separately. These inputs do not assert the paper’s joint compact pointed GHP conclusion for projected area.

*Formalization boundary.* Task2 BLOCKED: The literal printed BC24 joint weak law gives the complete original finite leaf-grid source on the actual original WP tree, via the proved fixed-vertex convention transfer and the constructed physical comparison. Realize the remaining explicit ordinary same-source geometry and the published raw limit in the exact native source used by the public Section 21 proofs. Required definitions: Realize the remaining explicit ordinary same-source geometry and the published raw limit in the exact native source used by the public Section 21 proofs.

*Literature.* [BC — Theorem 2; Proposition 39; Section 8.5 (67), Section 8.6, (72)](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bp-bc-finite-metric"

External metric/proxy convergence and density bounds extracted from the actual BC proof. The paper still constructs a common embedding and couples area/root within it.

:::

:::lemma_ "v5:ext:bp-skorokhod" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.Classical.skorokhod_representation, WP.Probability.Skorokhod.original_skorokhod_representation")
%%%
source := { document := "paper-v5", spans := #[{ page := "263", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Skorokhod representation for the compact coding processes", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 129, endLine := 139 } }] }
%%%

*Skorokhod representation for the compact coding processes.*

A weakly convergent sequence of laws on a Polish space admits copies on a common probability space converging almost surely. Apply this in the compact-contour/proxy-pseudometric path spaces used by BC, after subsequence extraction, to obtain uniform almost-sure convergence there.

*Parameters and scope.* This is a representation of the coding processes in their separable complete uniform function spaces. It does not by itself identify the area/root law or supply a representation theorem for the new local topology on arbitrary proper nonlength spaces.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original statement on an arbitrary Polish space has an actual product-path probability with all exact marginals and almost sure convergence of the entire sequence. A common unit-interval seed, exact CDF quantiles and a limit-law-null-boundary continuity code prove it. Both original direct finite observation consumers also use the checked proof.

*Literature.* [Skorokhod representation theorem — BC Section 8.5, equation (67), invoked appSa:130–139](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bp-skorokhod"

The classical Skorokhod representation theorem is used explicitly through BC’s (67) coupling. The separate paper proof constructs all metric, measure and root comparisons within that representation.

:::

:::lemma_ "v5:ext:bp-bc-area-contour" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.BC.actual_finite_origin_Y13_ordinary_leaf_transfer_along_sizes")
%%%
source := { document := "paper-v5", spans := #[{ page := "263", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — BC full-area sample and conditional contour-index law", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 176, endLine := 189 } }] }
%%%

*BC full-area sample and conditional contour-index law.*

Conditionally on the surface and coding sample $`Y_n` from full normalized area, and let $`T_n` be its nearest leaf-time. BC (73)–(74) give $$`d_n(Y_n,z_n(T_n))\to0\ \text{in probability},\qquad q_n=\operatorname{Law}(T_n\mid\text{coding})\Longrightarrow\operatorname{Leb}_{[0,1]}\ \text{in probability}.` The first assertion is annealed; the second concerns the random conditional law.

*Parameters and scope.* d\_n=n^(−1/4)d; z\_n(s) is the representative of the nearest contour leaf. Full area rather than a uniformly chosen cusp is sampled.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The original rounded full-area contour time has conditional uniform limit and vanishing actual quarter-scaled nearest-leaf distance. The same strict tree, labelled leaf, area point and ordinary contour orientation are used. The published contour-height input remains explicit.

*Literature.* [BC — Section 8.7, (73)–(74) and triangle-grouping proof](https://arxiv.org/abs/2508.18792v1)
:::

:::proof "v5:ext:bp-bc-area-contour"

BC Section 8.7 groups developed strips into ideal triangles of equal area π to prove conditional equidistribution of contour time, then passes to nearest leaf time. Its proof clarifies that (74) is convergence in probability of conditional laws.

:::

:::lemma_ "v5:ext:bp-probability-transport" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.Classical.unitIntervalQuantile_hasLaw, WP.V5.Brownian.Classical.uniform_cdf_quantile_convergence, WP.V5.Brownian.Classical.finite_measure_transport_prokhorov, WP.V5.Brownian.Classical.ConditionalTransport.realLaw_supported, WP.V5.Brownian.Classical.ConditionalTransport.quantile_eq_real_quantile, WP.V5.Brownian.Classical.ConditionalTransport.measurable_quantile, WP.V5.Brownian.Classical.ConditionalTransport.quantile_hasLaw, WP.V5.Brownian.Classical.ConditionalTransport.measurable_conditionalBadMass, WP.V5.Brownian.Classical.ConditionalTransport.quantile_displacement_le_cdfDefect, WP.V5.Brownian.Classical.ConditionalTransport.conditional_transport_prokhorov_in_probability, WP.V5.Brownian.Classical.ConditionalTransport.measurable_realLaw, WP.V5.Brownian.Classical.ConditionalTransport.measurable_cdfDefect, WP.V5.Brownian.Classical.ConditionalTransport.weak_probability_iff_levyProkhorov, WP.V5.Brownian.Classical.ConditionalTransport.random_conditional_quantile_convergence, WP.V5.Brownian.Classical.ConditionalTransport.conditional_resampling_kernel, WP.V5.Brownian.Classical.ConditionalTransport.conditional_resampling_convergence, WP.V5.Brownian.Classical.ConditionalTransport.realLaw, WP.V5.Brownian.Classical.ConditionalTransport.quantile, WP.V5.Brownian.Classical.ConditionalTransport.cdfDefect, WP.V5.Brownian.Classical.ConditionalTransport.conditionalBadMass, WP.V5.Brownian.Classical.ConditionalTransport.WeakInProbabilityToUniform, WP.V5.Brownian.Classical.ConditionalTransport.resamplingMeasure")
%%%
source := { document := "paper-v5", spans := #[{ page := "263", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Quantile coupling and Prokhorov coupling bound", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 187, endLine := 226 } }] }
%%%

*Quantile coupling and Prokhorov coupling bound.*

If probability laws $`q_n` on $`[0,1]` converge weakly to Lebesgue measure, their CDFs converge uniformly to the identity and the generalized inverse coupling $`T_n=F_n^{-1}(U_n)` has $`|T_n-U_n|\to0`. For a coupling of finite measures of equal total mass, a bound $`\pi\{d(x,y)>\epsilon\}\le\epsilon` implies Prokhorov distance at most $`\epsilon`.

*Parameters and scope.* Apply pathwise to random conditional laws and pass to convergence in probability. The metric coupling controls measures in the same ambient metric space. Root coupling is a separate geometric obligation.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. All 16 original probability transport obligations have Lean proofs. The same actual inverse CDF is measurable, induces the correct kernel law, preserves the joint law through conditional resampling, and converges in probability with the stated Prokhorov bounds.

*Literature.* Classical CDF and Prokhorov coupling criteria — Unnumbered appSa:187–194,221–226
:::

:::proof "v5:ext:bp-probability-transport"

Classical distribution/transport facts; the CDF implication uses the continuous limiting CDF. Mathlib CDF and Lévy–Prokhorov metric provide pieces, but this exact conditional quantile construction and coupling theorem require matching/implementation.

:::

:::lemma_ "v5:ext:bp-cusp-coordinates" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Geometry.HyperbolicCusps.actual_unit_cusp_coordinate_metric_speed, WP.Geometry.HyperbolicCusps.actual_unit_cusp_log_coordinate_area, WP.Geometry.HyperbolicCusps.actual_unit_cusp_log_coordinate_tail_area, WP.Geometry.HyperbolicCusps.projected_actual_cusp_area_eq_arclength")
%%%
source := { document := "paper-v5", spans := #[{ page := "263", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Unit cusp geometry and area law", text := some { path := "source/arxiv-v5/appSa-brownian-transfer.tex", startLine := 196, endLine := 205 } }] }
%%%

*Unit cusp geometry and area law.*

A unit hyperbolic cusp has coordinates $`(t,s)\in[0,\infty)\times\mathbb R/\mathbb Z`, metric $`dt^2+e^{-2t}ds^2` and area $`e^{-t}ds\,dt`. Projection to $`t=0` pushes all cusp area to boundary arclength. The tail beyond depth $`u>0` has area $`e^{-u}`.

*Parameters and scope.* Cusp boundary has length one; t is vertical hyperbolic depth. Multiple cusp interiors are disjoint in the unit-collar regime.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The same actual period-one quotient cusp has the prescribed ambient metric speeds and exact log-height area density, including depth-tail mass and the arclength pushforward to its boundary. These results do not require finite area.

*Literature.* Hyperbolic upper-half-plane model — Explicit calculation in appSa:196–203; Mathlib UpperHalfPlane/Metric.lean:42 and Measure.lean:49,77
:::

:::proof "v5:ext:bp-cusp-coordinates"

Direct upper-half-plane cusp coordinate calculation. Mathlib UpperHalfPlane.dist\_eq and its hyperbolic volume construction are relevant verified pieces, but no complete quotient cusp projection theorem was found.

:::

:::theorem "v5:ext:bp-clg-tangent-coding" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.TangentCoding.actual_clgLifetimeTripletDensity, WP.Probability.Wiener.original_scaledExcursion_middle_positiveBridge, WP.Probability.Wiener.original_pinnedRadial_windowMiddle_resampling_full_continuous, WP.Probability.Wiener.original_wienerVectorBridge_joint_law, WP.Probability.Wiener.original_wienerCompactPinnedRadius_unit_law, WP.Probability.Wiener.continuous_reconstructWienerRadius, WP.Probability.Wiener.wienerVectorBridge_condition_terminal, WP.Probability.Wiener.tendsto_wienerCompactRadius_terminalPinning, WP.Probability.Wiener.shiftedRadialWiener_endpoint_bridge_lintegral, WP.Probability.Wiener.shiftedRadialWiener_endpoint_positiveBridge_lintegral, WP.Probability.Wiener.original_pinnedRadius_scaledExcursion_law, WP.Probability.Wiener.original_radialWiener_gap_positiveBridge_lintegral, WP.Probability.Wiener.original_radialWiener_history_terminalBall_lintegral, WP.Probability.Wiener.original_shiftedRadial_endpoint_quadraticDensity, WP.Probability.Wiener.tendsto_shiftedRadialTerminalBallMass_normalized, WP.Probability.Wiener.wienerCompactBridge_positive_survival_above, WP.Probability.Wiener.tendsto_radialEntranceBallMass_normalized, WP.Probability.Wiener.shiftedRadialTerminalBallMass_normalized_le, WP.Probability.Wiener.original_pinnedRadial_prefix_law, WP.Probability.Wiener.original_pinnedRadial_gap_positiveBridge_lintegral, WP.Probability.Wiener.original_radialWiener_history_continuation_lintegral, WP.Probability.Wiener.original_pinnedRadial_windowTriplet_lintegral, WP.Probability.Wiener.originalPositiveBridgeKernel_isProbabilityMeasure, WP.Probability.Wiener.original_pinnedRadial_windowMiddle_resampling, WP.V5.Brownian.TangentCoding.clgPlaneLifetimeReadout_tailMinimum_eq, WP.V5.Brownian.TangentCoding.clgPlaneRadialWiener_tailMinimum_lintegral, WP.Probability.Wiener.map_min_independent_uniformIntervals, WP.Probability.Wiener.radialWiener_futureMinimum_lintegral, WP.Probability.Wiener.indepFun_wienerTerminal_compactBridge, WP.Probability.Wiener.killedWienerEndpoint_eq_bridgeWeight, WP.Probability.Wiener.ae_wienerCompactBridge_positive_survival_above, WP.Probability.Wiener.shifted_radialWiener_compactPathLaw, WP.Probability.Wiener.shifted_radialWiener_survival, WP.Probability.Wiener.shifted_radialWiener_minimum_law, WP.V5.Brownian.BC.WPQStarClassCoupling.actual_CLG_canonical_lifetime_source, WP.V5.Brownian.TangentCoding.actual_clg_high_lifetime_pair, WP.V5.Brownian.BC.WPQStarClassCoupling.actual_CLGLocalizedPathPair_of_high_lifetime_event, WP.V5.Brownian.BC.WPQStarClassCoupling.actual_measured_Y14_on_canonical_snakes") (uses := "v5:def:bp-brownian-coding")
%%%
source := { document := "paper-v5", spans := #[{ page := "264", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — CLG metric tangent coupling and all-preimage coding windows", text := some { path := "source/arxiv-v5/appSb-brownian-measure.tex", startLine := 10, endLine := 39 } }] }
%%%

*CLG metric tangent coupling and all-preimage coding windows.*

CLG Proposition 4 couples every fixed-radius metric ball of a sufficiently enlarged Brownian sphere with the Brownian-plane ball, with arbitrarily high probability. On its event $`F_\Lambda`, with duration $`T=\Lambda^4`, Lemma 5 puts ALL finite r-ball preimages in $`[0,\gamma_\Lambda(A)]\cup[\eta_\Lambda(A),T]` and ALL plane preimages in $`[-\eta_\infty(A),\gamma_\infty(A)]`. Lemma 6 identifies ball membership and quotient distances under $`s\mapsto s` and $`s\mapsto s-T`, with matching endpoints.

*Parameters and scope.* For fixed r>0 and error ε>0, the coupling exists for all sufficiently large Λ. A>1 is CLG’s auxiliary cutoff, not area or cusp density. This input is metric plus precise coding-window information; measured preservation is a separate paper deduction.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original exterior joint histories and radial minima have the proved explicit density. For the finite middle, the true three-coordinate compact pinned bridge is independent of its terminal vector and has the normalized excursion radial law at duration one. The actual terminal small-ball conditional compact radius converges weakly to that pinned radius. The shifted radial compact path has the explicit scalar positive-bridge disintegration at its true terminal height. The exact time and amplitude scaling identifies the whole pinned path with the original scaled excursion. The Markov split identifies the true gap conditional on the entire past and its terminal radius for the unpinned process. Terminal small-ball history weighting and its normalized endpoint heat kernel limit are proved, as is the exact normalized scalar threshold formula. The original pinned prefix has an exact weighted measure identity and the gap given the full left window and its terminal height has the positive bridge law. Both actual outer windows enter the exact positive-bridge resampling identity for every right cutoff strictly before the final endpoint. The whole terminal right window is included in the exact Borel positive-bridge disintegration of the original scaled excursion. At the original duration Λ⁴, the two complete physical windows and the outside minimum have the exact printed Radon–Nikodym density against the original plane lifetime triplet. The proof uses the genuine independent radial window laws, the pinned excursion and the same physical minimum readouts.

*Literature.* [CLGPlane — Proposition 4 and proof; Lemmas 5(i),(ii),6; equations (7),(9)–(12)](https://arxiv.org/html/1204.5921v1)
:::

:::proof "v5:ext:bp-clg-tangent-coding"

Primary Proposition 4 and Lemmas 5–6 were checked in arXiv v1. All-preimage exclusion, rather than a chosen representative map, is needed for equality of the restricted pushforward volumes.

:::

:::lemma_ "v5:ext:bp-measured-reconstruction" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.MeasuredGeometry.PolishPointedProbability, WP.V5.MeasuredGeometry.PointedProbabilityClass, WP.V5.MeasuredGeometry.pointedProbabilityGPDistance, WP.V5.MeasuredGeometry.SampledMatrix, WP.V5.MeasuredGeometry.finiteSampleMatrix, WP.V5.MeasuredGeometry.finiteSampleLaw, WP.V5.MeasuredGeometry.finiteSampleMatrix_measurable, WP.V5.MeasuredGeometry.finiteSampleLaw_probability, WP.V5.MeasuredGeometry.sampled_pointed_reconstruction, WP.V5.MeasuredGeometry.random_sampled_pointed_reconstruction, WP.V5.MeasuredGeometry.pointedProbabilityClass_polish, WP.V5.MeasuredGeometry.pointedGP_iff_sampled_weak")
%%%
source := { document := "paper-v5", spans := #[{ page := "264", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Determination of rooted measured laws by all sampled metric laws", text := some { path := "source/arxiv-v5/appSb-brownian-measure.tex", startLine := 40, endLine := 45 } }] }
%%%

*Determination of rooted measured laws by all sampled metric laws.*

A probability metric-measure space on its support is determined up to measure-preserving isometry by the joint distribution of the infinite distance matrix of an independent measure sample. With a separately marked root, include all root-to-sample distances; equality of all finite sampled pointed metric laws determines the rooted measured law. The corresponding reconstruction also determines distributions of random rooted measured spaces.

*Parameters and scope.* Use separable complete metric spaces with probability measures; for the application the Brownian sphere is compact and naturally measured. Full-support identification is on support plus marked root. A deterministic reconstruction theorem alone must be combined with the distributional version or the relevant separating sampled tests.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial proof depended on unproved inputs. The four original generic all-Polish pointed-probability reconstruction/sampling statements now follow from the single precisely sourced LVW classical leaf. Original iid sampled matrices, root union support, full probability normalization and weak topology are retained. The actual Brownian coding/root/volume identification is a separate paper application and is not provided by this generic reconstruction theorem.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [GPW / Gromov reconstruction — Exact reconstruction/separating-class theorem and marked random-law extension pending verification](https://arxiv.org/abs/math/0609801)
:::

:::proof "v5:ext:bp-measured-reconstruction"

Gromov reconstruction is the classical ingredient implicit in the paper’s phrase that multipointed identities determine the rooted metric-measure law. GPW’s paper is the natural primary reference, but the exact theorem/lemma locator and marked/random version have not yet been verified in this extraction. Preserve that documentation gap rather than treating metric-only rerooting as measured rerooting.

:::

:::theorem "v5:ext:bp-sphere-reroot" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Brownian.MeasuredReroot.originalFiniteRerootMatrices_of_contour_reroot, WP.V5.Brownian.MeasuredReroot.original_measured_brownian_reroot_of_finite_distance_matrices") (uses := "v5:def:bp-brownian-coding")
%%%
source := { document := "paper-v5", spans := #[{ page := "264", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Brownian-sphere uniform rerooting and multipointed identities", text := some { path := "source/arxiv-v5/appSb-brownian-measure.tex", startLine := 40, endLine := 44 } }] }
%%%

*Brownian-sphere uniform rerooting and multipointed identities.*

Le Gall Theorem 8.1 identifies the law of the distinguished rooted Brownian sphere with its law rooted at a conditionally volume-uniform point. Its multipointed identities hold for every integer number of additional sampled points and nonnegative measurable functions of the multipointed compact metric space.

*Parameters and scope.* The external theorem is stated for pointed/multipointed metric laws. The paper uses those identities to identify the measured rooted law; that extension is an explicit deduction below.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original finite rooted matrices follow from the fixed contour time rotation of the normalized Brownian snake, using its exact distance equivariance and a measure-preserving shift of all independent volume marks. The entire measured sphere reroot law follows by the proved finite-to-empirical limit. The published fixed-time path law and its same contour D\* compatibility remain classical explicit inputs.

*Literature.* [LeGallGeodesics — Theorem 8.1 and proof](https://arxiv.org/html/0804.3012v1)
:::

:::proof "v5:ext:bp-sphere-reroot"

Primary Theorem 8.1 and its proof were checked. Multipointed sampling identities retain the same natural normalized volume μ.

:::
