import Papers.WP.Proof.Statements
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Papers.WP.Proof.Spectral.Huang.Classical.HuangCoefficientNormExternal
import Papers.WP.Proof.Spectral.Huang.Classical.HuangTracePrimitives
import Papers.WP.Proof.Spectral.Huang.Classical.HuangWeightedExtensionClassical
import Papers.WP.Proof.Spectral.Huang.Classical.OriginalCuspPolynomialityClassical
import Papers.WP.Proof.Spectral.Huang.FirstMoment.J9
import Papers.WP.Proof.Spectral.Huang.FirstMoment.J9Bridge
import Papers.WP.Proof.Spectral.Huang.Polynomial.PrintedCoefficientBounds
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Existence
import Papers.WP.Proof.Critical.ActualPantsFigureEight
import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.External.CriticalVolumeBounds
import Papers.WP.Proof.External.V5WeilPeterssonMass
import Papers.WP.Proof.Geometry.ActualCollarThreshold
import Papers.WP.Proof.Geometry.ActualCuspCutoff.QuantitativeHeatSmoothing
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Fibers
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Quotient
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.SelbergHeat
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.SourceRepetitions
import Papers.WP.Proof.Geometry.ActualStandardCuspTailAvoidance
import Papers.WP.Proof.Geometry.ActualStandardCuspTailInCut
import Papers.WP.Proof.Geometry.ActualStandardCuspTails
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.Global
import Papers.WP.Proof.Geometry.OriginalGeodesicEndUniqueness
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryDiskAnnulus
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.SourceExistence
import Papers.WP.Proof.Spectral.Chebyshev.Definitions
import Papers.WP.Proof.Spectral.Classical.GenericSelfAdjointGap
import Papers.WP.Proof.Spectral.CriticalMatching.Complement.KernelComplementResolvent
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity
import Papers.WP.Proof.Spectral.Cusps.ActualShenWuVanishingGap
import Papers.WP.Proof.Spectral.Huang.ActualDistribution.OriginalMovingWeighted
import Papers.WP.Proof.Spectral.Huang.ActualDistribution.OriginalWeightedDistribution
import Papers.WP.Proof.Spectral.Huang.ActualDistribution.OriginalWeightedLemma
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.OriginalDeterministicInput
import Papers.WP.Proof.Spectral.Huang.AllCusps.ActualAllCuspTransfer
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualBorelQuotientMultiplier
import Papers.WP.Proof.Spectral.Huang.AmbientSource.BruinHeightAdmissibility
import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalPolynomialSpectralReadout
import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalPolynomialTraceToolkit
import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel
import Papers.WP.Proof.Spectral.Huang.AmbientTransfer.Retained
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.SourceCoefficientsComplete
import Papers.WP.Proof.Spectral.Huang.Envelope.HuangEnvelopeComplete
import Papers.WP.Proof.Spectral.Huang.FirstMoment.FirstMomentComplete
import Papers.WP.Proof.Spectral.Huang.FirstMoment.OriginalMovingAdditive
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchySignedMeasure
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureIdentity
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureLinearBound
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.RemovedTraceDecomposition
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBernsteinJets
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialOriginal
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorCountFromTrace
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorCountNative
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.OriginalDetectorLemma
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspResponse
import Papers.WP.Proof.Spectral.Huang.RecordSource.NativeIntegrationSupport
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.AllCuspRetainedMass
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.NormalizedRetainedMassClassical
import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.LiteralTailSkeletonComplete
import Papers.WP.Proof.Spectral.Huang.Sublinear.OriginalRetainedRecords
import Papers.WP.Proof.Spectral.ModelSpectrum.OriginalFunnelModelSpectrum
import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantComplexSelbergSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiEvaluation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergComplexEulerProduct
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ActualRealPoleDivisor
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ActualWidthOneDenominators
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.IntrinsicJordanHeat
import Papers.WP.Proof.Spectral.V5CauchyJumpStatements
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.V5MultiplierStatements
import Papers.WP.Proof.Spectral.ZeroModes.ClosedSymmetry
import Papers.WP.Proof.Spectral.ZeroModes.SmoothPdeDomain
import Papers.WP.Proof.Spectral.ZeroModes.SmoothZeroEnergy
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusPrimitiveDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.ScalarDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryVolume
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereVolumeBounds
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereVolumeRate
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryStatements
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.Whole
import Papers.WP.Proof.V5.ShortCurves.Statements
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Classical inputs: spectral and geometric analysis" =>

# v5: Classical inputs: spectral and geometric analysis

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::theorem "v5:ext:wp-positive-finite-cusped" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.V5.wp_cusp_volume_positive, WP.External.V5.wp_cusp_mass_positive_finite") (uses := "v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "4", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive finite total WP mass for stable cusped types", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 3, endLine := 18 } }, { citation := "Source convention or proof step — Positive finite total WP mass for stable cusped types", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 120, endLine := 128 } }] }
%%%

*Positive finite total WP mass for stable cusped types.*

For every stable pair $`(g,n)` with $`n\ge1`, the actual orbifold volume satisfies $`0<V_{g,n}<\infty`. This supplies the finite nonzero denominator of the normalized WP probability law; it does not assert any large-genus asymptotic.

Mirzakhani's positive volume-polynomial theorem gives a finite strictly positive constant coefficient at zero boundary lengths. In the effective-quotient convention of the Inventiones article, the $`(1,1)` volume is twice the paper's orbifold volume; dividing by the generic stabilizer order two preserves strict positivity and finiteness. No numerical constant is transported without this conversion. This source check covers $`n\ge1`; it makes no separate source claim for $`n=0`.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact abstract classical cohomology/WP realization and its same-family orbifold measure remain explicit data; no concrete moduli construction or actual symplectic realization is asserted.

*Literature.* [MirInv — Theorem 1.1, printed p.180; Theorem 6.1, p.206; zero lengths/cusps p.186; stable recurrence and initial types pp.203–204](https://www.labri.fr/perso/vdelecro/toprint/mirzakhani1-pdf2up.pdf) [MirJAMS — Printed pp.3–4: generic automorphisms and the elliptic-involution factor at (1,1)](https://www.labri.fr/perso/vdelecro/toprint/mirzakhani2-pdf2up.pdf)
:::

:::proof "v5:ext:wp-positive-finite-cusped"

Apply the positive finite polynomial coefficients at zero lengths. Account for the generic order-two stabilizer at (1,1). The normalization conversion is an inference from orbifold integration and the cited automorphism discussion.

:::

:::theorem "v5:ext:finite-area-laplacian" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.ActualOperator.exists_actual_compact_ball_cutoff, WP.V5.Task2.CriticalMoving.ActualOperator.pde_eigenL2Vectors_subset_eigenspace, WP.V5.Task2.CriticalMoving.ActualOperator.finite_area_noncompact_gap, WP.V5.Stage1.CriticalComplement.kernel_complement_resolvent_extend, WP.V5.Task2.CriticalMoving.ActualOperator.zero_eigenspace_eq_constants, WP.V5.Task2.CriticalMoving.ActualOperator.laplacian_formal_adjoint_of_compact_core, WP.V5.Stage1.FermiCollar.actual_smooth_const_of_gradientEnergy_eq_zero, WP.V5.Spectral.OriginalRayleigh.source_formal_adjoint, WP.V5.Spectral.OriginalRayleigh.source_energy_eq_domain_inner, WP.V5.Task2.CriticalMoving.ActualOperator.laplacian_selfAdjoint, WP.V5.Task2.CriticalMoving.ActualOperator.laplacian_nonnegative, WP.V5.Task2.CriticalMoving.ActualOperator.finite_area_eigenspaces, WP.V5.Task2.CriticalMoving.ActualOperator.finite_area_subquarter_finite, WP.V5.Task2.CriticalMoving.ActualOperator.finite_area_noncompact_spectrum, WP.V5.Task2.CriticalMoving.ActualOperator.eigenspace_carrier_eq_pde")
%%%
source := { document := "paper-v5", spans := #[{ page := "12", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite-area hyperbolic Laplacian and subquarter spectrum", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 120, endLine := 128 } }] }
%%%

*Finite-area hyperbolic Laplacian and subquarter spectrum.*

On a connected complete finite-area cusped hyperbolic surface without boundary (at least one cusp), the nonnegative self-adjoint Laplace–Beltrami operator on $`L^2(X,dA)` has the constant functions as its zero eigenspace, essential spectrum beginning at $`1/4`, and discrete spectrum of finite multiplicity below $`1/4`. The positive subquarter eigenvalues include both cuspidal and residual eigenvalues. These statements concern the actual geometric operator and its self-adjoint realization.

The paper invokes this background at its initial spectral conventions. An exact independent theorem locator and a faithful Lean realization are still to be verified; this node is not yet an approved external admission. The complete infinite-area two-cusp funnel used later is a different object and needs its own spectral arguments.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial registration recorded the statements before their proofs. The original zero mode and one-quarter capped gap are proved under their registered ordinary inputs. An actual smooth square-integrable PDE eigensection belongs to the original closed eigenspace, using compact tests and the registered self-adjointness on the same quotient. The reverse direction is the separate remaining local regularity statement.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Hejhal, The Selberg Trace Formula for PSL(2,R), Vol.2; exact theorem locator pending.
:::

:::proof "v5:ext:finite-area-laplacian"

Verify the precise finite-area spectral theorem and domain hypotheses in an independent source, then construct the actual operator. Do not infer these facts from a freely specified spectral interface.

:::

:::proposition "v5:ext:shen-wu-short-pants" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ShortPantsResidual.original_shenWuPantsBound, WP.V5.Spectral.ShortPantsResidual.wp_shenWu_length_pants_at_least, WP.V5.Spectral.ShortPantsResidual.shenWu_length_pants_intensity_tendsto")
%%%
source := { document := "paper-v5", spans := #[{ page := "68", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Shen–Wu short-pants probability bound", text := some { path := "source/arxiv-v5/14-geometry.tex", startLine := 55, endLine := 65 } }] }
%%%

*Shen–Wu short-pants probability bound.*

For the pants count $`N_g` at length $`L_g`, $`\liminf\mathbb P^{\rm WP}_{g,n}(N_g\ge1)\ge\liminf V_{g,n-1}^2/(V_{g,n}V_{g,n-2})`.

*Parameters and scope.* g→∞,n/√g→∞,Lg=(√g/n)^1/2. No n=o(g) hypothesis in Proposition35.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The published same-WP-space short-pants probability bound is derived from the paper’s original exact first and second moment, with intensity tending to infinity in the fully unrestricted fast-cusp regime. The sole admitted root in the bound is the registered ordinary GIKM input.

*Literature.* [SW — Proposition35 in arXivv4, independently checked](https://arxiv.org/html/2203.15681v4#S5.SS3)
:::

:::proof "v5:ext:shen-wu-short-pants"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:buser-noncompact" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "68", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Noncompact Buser upper bound", text := some { path := "source/arxiv-v5/14-geometry.tex", startLine := 67, endLine := 71 } }] }
%%%

*Noncompact Buser upper bound.*

$`\mathcal R(X)\le c\mathfrak h(X)` for a universal $`c>0`.

*Parameters and scope.* Complete noncompact finite-area hyperbolic surface; R is mean-zero H¹ Rayleigh infimum, not necessarily an eigenvalue.

*Formalization boundary.* Task2 BLOCKED: Missing a common actual finite-area surface Sobolev H¹/form domain, L² space with area measure, nonnegative Laplacian/Friedrichs form, cusp Fourier constant terms, Eisenstein-residue and cuspidal spectral subspaces, their orthogonal projections and actual spectral multiplicities. SpectralGeometry only supplies an Option ℝ ordered positive-eigenvalue catalogue and two classical pants consequences. Generic Mathlib Hilbert spectral facts do not provide these surface objects or identifications.

*Literature.* [Buser — Theorem7.1](https://doi.org/10.24033/asens.1426) [SW — Theorem11, independently checked](https://arxiv.org/html/2203.15681v4#S2.SS5)
:::

:::proof "v5:ext:buser-noncompact"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:collar" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Stage1.CollarLifted.actual_collar_geometry, WP.Geometry.HyperbolicThin.actual_short_axes_meet_commute, WP.Geometry.HyperbolicThin.actual_full_short_primitive_axis_injOn, WP.Geometry.HyperbolicThin.actual_full_short_classes_disjoint")
%%%
source := { document := "paper-v5", spans := #[{ page := "70", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Hyperbolic collars and short simplicity", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 118, endLine := 130 } }] }
%%%

*Hyperbolic collars and short simplicity.*

Distinct simple geodesics of lengths less than $`2\operatorname{arcsinh}1` are disjoint; primitive geodesics below this threshold are simple. Sufficiently short simple geodesics have embedded inward half-collars of width one. A nonperipheral essential free homotopy class has a unique closed geodesic representative.

*Parameters and scope.* The width-one inward collar is asserted only for sufficiently small waist; it is not asserted at every length below2arsinh1.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The exact ordinary collar threshold 2 arsinh(1) is realized on the genuine original source through the actual hyperbolic axis commutator and the normalized deck dictionary. Every original primitive below this threshold is simple and distinct such primitives are disjoint. The remaining ordinary input is the coherent central real lift.

*Literature.* [BuserBook — Theorems4.1.6 and4.4.6 as explicitly cited by SW Prop35 and HTSphere§1.1](https://doi.org/10.1007/978-0-8176-4992-0) [HTSphere — §1.1 confirms primitive simplicity threshold](https://arxiv.org/html/2209.15568v3#S1.SS1)
:::

:::proof "v5:ext:collar"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:mir-integration" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "70", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — WP multicurve integration", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 132, endLine := 147 } }] }
%%%

*WP multicurve integration.*

The WP integral of an ordered disjoint multicurve length statistic is the integral of the product of its component WP volumes against $`\prod_j\ell_j\,d\ell_j`, weighted by cusp-label and symmetry factors. Pants specialization has $`(n)_{2r}/2^r`; mixed critical specialization has $`(n)_{2r}/2^{r+k}`. There is no factorial divisor for ordering the curves.

*Parameters and scope.* Ordered disjoint curve orbits, stable cut surfaces, nonnegative measurable length tests; exact cusp allocations and symmetry factors are part of the input.

*Formalization boundary.* Task2 BLOCKED: The ordered-orbit integration interface and pants specialization have exact normalization, but no statement realizes them on the common actual moduli, cut data and WP measure. A bare interface declaration is not its realization theorem.

*Literature.* [MirInv — geometric integration formula; source gives no theorem number](https://doi.org/10.1007/s00222-006-0013-2) [SW — Lemma29, pants conventions](https://arxiv.org/html/2203.15681v4) [MP — Proposition4.2, nonseparating side exchange](https://arxiv.org/abs/1710.09727v2)
:::

:::proof "v5:ext:mir-integration"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:eq:PS4" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.ShortCurves.classical_boundary_volume_estimate")
%%%
source := { document := "paper-v5", spans := #[{ page := "70", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PS4", citation := "14.7 — Uniform ordinary boundary-volume inequality", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 148, endLine := 157 } }] }
%%%

*14.7 — Uniform ordinary boundary-volume inequality.*

Mirzakhani's boundary estimate \[Mir; Lemma 3.2\], in the form
of \[SW; Lemma 14\],


$$`1\le\frac{V_{g,m}(\mathbf x)}{V_{g,m}}
       \le\exp\!\left(\frac12\sum_jx_j\right)`


is uniform in the topological type. For fixed $`r`, it replaces the
boundary volume in (14.6) by $`V_{g,n-r}(1+O_r(L))` when
all $`I_j\subset[0,L]`.

*Parameters and scope.* All stable(g,m),nonnegative lengths; uniform in topology. For fixed r nonzero lengths≤L the ratio is1+O\_r(L).

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The exact original public statement and specified same-family geometric interfaces are retained. The complete numerical or actual curve-integral proof is checked separately in audit/v5/short-curves-complete; it uses no new classical admission or desired statistical premise. Where present, the only inherited proof roots are GIKM and shared closed-kappa positivity. The common concrete DM/WP, cut and tight-geometry realizations remain explicit ordinary implementation obligations.

*Literature.* Mir — Lemma3.2 [SW — Lemma14(1), independently checked](https://arxiv.org/html/2203.15681v4#S3.SS1)
:::

:::proof "v5:eq:PS4"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:minmax" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "71", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Min–max below the essential spectrum and its pants specialization", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 247, endLine := 265 } }, { citation := "Source convention or proof step — Min–max below the essential spectrum and its pants specialization", text := some { path := "source/arxiv-v5/14-geometry.tex", startLine := 71, endLine := 71 } }] }
%%%

*Min–max below the essential spectrum and its pants specialization.*

For a nonnegative self-adjoint operator, an $`N`-dimensional trial subspace with every Rayleigh quotient at most $`a<\inf\sigma_{\mathrm{ess}}` gives at least $`N` discrete eigenvalues at most $`a`, counting zero and multiplicity. In the closed-form formulation the trial subspace lies in the form domain. Restricting to the orthogonal complement of the constant removes at most one dimension. For a complete connected cusped finite-area hyperbolic surface the essential threshold is $`1/4`; $`N` interior-disjoint two-cusp pants of sufficiently small waist length at most $`L`, with $`6L<1/4`, therefore give at least $`N-1` positive discrete eigenvalues at most $`6L`.

*Parameters and scope.* Retain nonnegative self-adjointness, the correct operator or closed-form domain, essential-spectrum threshold and trial-space dimension. The zero mode counts until explicitly removed. The localized pants estimate is a specialization, not the generic spectral theorem.

*Formalization boundary.* Task2 BLOCKED: Missing a common actual finite-area surface Sobolev H¹/form domain, L² space with area measure, nonnegative Laplacian/Friedrichs form, cusp Fourier constant terms, Eisenstein-residue and cuspidal spectral subspaces, their orthogonal projections and actual spectral multiplicities. SpectralGeometry only supplies an Option ℝ ordered positive-eigenvalue catalogue and two classical pants consequences. Generic Mathlib Hilbert spectral facts do not provide these surface objects or identifications.

*Literature.* [HTSphere — Lemmas5.1–5.3; Lemma5.3 independently checked](https://arxiv.org/html/2209.15568v3#S5) [SW — Theorem7 (min–max), Theorem11 for separate Buser input](https://arxiv.org/html/2203.15681v4#S2.SS3)
:::

:::proof "v5:ext:minmax"

The paper recalls explicit form-domain distance cutoffs and the min–max argument. Their deterministic energy/norm estimates are a separate local node reused in the residual double argument.

:::

:::proposition "v5:ext:ht-fixed-genus-spectrum" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "72", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fixed-genus large-cusp small-eigenvalue count", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 343, endLine := 351 } }] }
%%%

*Fixed-genus large-cusp small-eigenvalue count.*

For every $`\varepsilon>0` there is $`C(\varepsilon)>0`, independent of the fixed genus, such that for every fixed $`g\ge0`, as $`n\to\infty`, a WP-random surface has at least $`C(\varepsilon)n` eigenvalues below $`\varepsilon` with probability tending to one.

*Parameters and scope.* Order∀ε ∃Cε>0 ∀fixedg. Convergence rate may depend on genus; no uniformity in growing genus. Remove zero by reducing constant.

*Formalization boundary.* Task2 BLOCKED: Missing a common actual finite-area surface Sobolev H¹/form domain, L² space with area measure, nonnegative Laplacian/Friedrichs form, cusp Fourier constant terms, Eisenstein-residue and cuspidal spectral subspaces, their orthogonal projections and actual spectral multiplicities. SpectralGeometry only supplies an Option ℝ ordered positive-eigenvalue catalogue and two classical pants consequences. Generic Mathlib Hilbert spectral facts do not provide these surface objects or identifications.

*Literature.* [HTLargeN — Theorem1.1 original quantifiers independently checked](https://arxiv.org/html/2312.11412v4#S1.SS1)
:::

:::proof "v5:ext:ht-fixed-genus-spectrum"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:bmm-topological" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "73", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — BMM topological small-eigenvalue bound", text := some { path := "source/arxiv-v5/14a-residual-spectrum.tex", startLine := 42, endLine := 59 } }] }
%%%

*BMM topological small-eigenvalue bound.*

A complete finite-type Riemannian surface $`S` with compact possibly empty boundary and $`-\infty<\chi(S)<0` has at most $`-\chi(S)` eigenvalues at most $`\Lambda(S)`, with multiplicity. Here $`\Lambda(S)` is the infimum of Dirichlet spectral bottoms over disks, annuli and cross caps, and $`\Lambda(S)\ge\lambda_0(\widetilde S)`. Thus a boundaryless hyperbolic four-cusped sphere has at most two eigenvalues at or below $`1/4`, counting zero.

*Parameters and scope.* For boundary present the source uses Dirichlet Friedrichs extension. Apply only to the boundaryless four-cusp double, then deduce Neumann inequality.

*Formalization boundary.* Task2 BLOCKED: Missing a common actual finite-area surface Sobolev H¹/form domain, L² space with area measure, nonnegative Laplacian/Friedrichs form, cusp Fourier constant terms, Eisenstein-residue and cuspidal spectral subspaces, their orthogonal projections and actual spectral multiplicities. SpectralGeometry only supplies an Option ℝ ordered positive-eigenvalue catalogue and two classical pants consequences. Generic Mathlib Hilbert spectral facts do not provide these surface objects or identifications.

*Literature.* [BMM — Theorem1.5 and(1.4), independently checked](https://arxiv.org/html/1506.06541v1#S1)
:::

:::proof "v5:ext:bmm-topological"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:embedded-cusp-neighborhoods" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Geometry.HyperbolicCusps.actual_all_standard_cusp_tails, WP.Geometry.HyperbolicCusps.actual_primitive_period_gt_of_meets_standardCuspTail, WP.Geometry.HyperbolicModel.FiniteCut.actual_standardCuspTail_inside_short_cut")
%%%
source := { document := "paper-v5", spans := #[{ page := "74", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Embedded standard cusp neighborhoods", text := some { path := "source/arxiv-v5/14a-residual-spectrum.tex", startLine := 61, endLine := 67 } }, { citation := "Source convention or proof step — Embedded standard cusp neighborhoods", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 173, endLine := 176 } }] }
%%%

*Embedded standard cusp neighborhoods.*

Length-one standard cusp neighborhoods are embedded. In width-one cusp coordinates, the regions $`\{y>2\}` are embedded and pairwise disjoint.

*Parameters and scope.* Residual application uses length1/4 subtail area1/4; its containment in pants is proved locally. Critical intersection uses width-one coordinates y>2.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The actual width-one cusp tails at all Y ≥ 1 are simultaneously embedded and disjoint, with area 1/Y. The full high tail stays in the physical cut piece when the cutting periods are at most 2 log Y.

*Literature.* [HTMany — §4.1 as cited by v5; length-one disjoint neighborhoods independently found explicitly in§2.1 proof, lines114–116 of primary HTML](https://arxiv.org/html/2410.06093v2#S2.SS1) [HuangGap — Lemma5.2, independently checked: everyY>1 yields disjoint embedded width-one cusp regions](https://arxiv.org/html/2611.01477v1#S5.SS3)
:::

:::proof "v5:ext:embedded-cusp-neighborhoods"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:spectral-resolution" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "74", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite-area cusp spectral resolution", text := some { path := "source/arxiv-v5/14a-residual-spectrum.tex", startLine := 78, endLine := 102 } }] }
%%%

*Finite-area cusp spectral resolution.*

The finite-area hyperbolic Laplacian has an orthogonal cuspidal/residual/continuous spectral decomposition; the constant zero mode is separate and when cusps are present, continuous spectrum starts at $`1/4`. Spectral projections contract the closed energy form, and a vector spectrally supported in $`[\varepsilon,\infty)` satisfies $`\|v\|_2^2\le\mathcal E(v)/\varepsilon`. Cusp-form constant Fourier coefficients vanish on the embedded cusp cylinder, by their equation and vanishing near infinity.

*Parameters and scope.* Exact theorem locators in Hejhal/Iwaniec, even/odd form-sector identification and Fourier-domain compatibility remain to be independently verified before admission.

*Formalization boundary.* Task2 BLOCKED: Missing a common actual finite-area surface Sobolev H¹/form domain, L² space with area measure, nonnegative Laplacian/Friedrichs form, cusp Fourier constant terms, Eisenstein-residue and cuspidal spectral subspaces, their orthogonal projections and actual spectral multiplicities. SpectralGeometry only supplies an Option ℝ ordered positive-eigenvalue catalogue and two classical pants consequences. Generic Mathlib Hilbert spectral facts do not provide these surface objects or identifications.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [Hejhal — Vol2; exact theorem locator pending](https://doi.org/10.1007/BFb0061302) [Iwaniec — 2nded; exact theorem locator pending](https://doi.org/10.1090/gsm/053)
:::

:::proof "v5:ext:spectral-resolution"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:ht-fixed-genus-pants" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.ShortCurves.ht_fixed_genus_pants, WP.V5.Stage1.HTMoments.faithful_ht_fixed_genus_pants")
%%%
source := { document := "paper-v5", spans := #[{ page := "74", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fixed-genus large-cusp pants count", text := some { path := "source/arxiv-v5/14a-residual-spectrum.tex", startLine := 142, endLine := 148 } }] }
%%%

*Fixed-genus large-cusp pants count.*

For each fixed $`0<L<2\operatorname{arcsinh}1` there is $`c(L)>0` such that for every fixed $`g\ge0`, $`\mathbb P^{\rm WP}_{g,n}(N_L\ge c(L)n)\to1`. The proof permits any positive $`c(L)<LJ_1(j_0)I_1(j_0L/(2\pi))/(4\pi)`.

*Parameters and scope.* ∀0<L<2arsinh1 ∃cL>0 ∀fixedg; the explicit allowed constant below is genus-independent, although errors may depend on g.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The original literal count and length window have the full original quantifier order: one positive c(L) before every fixed genus, including 0 and 1, and probability tends to 1 as cusps grow. The old weak Lean initialization omitted the ordinary SAME-family restriction/gluing, collar and Mirzakhani integration couplings; this one header is explicitly corrected, with its old complete TYPE archived and no old-type equality claim. First/two-factorial moments, integrability, variance and concentration are genuine proofs, depending only on the independently sourced Manin--Zograf and HT fixed finite-boundary-box volume inputs. All 116 other old public types and 33 DATA values are strictly unchanged. The common actual WP/curve/cut-family realization remains a separate Stage2 obligation.

*Literature.* [HTLargeN — §5 eq(5.1), final Chebyshev constant independently checked](https://arxiv.org/html/2312.11412v4#S5)
:::

:::proof "v5:ext:ht-fixed-genus-pants"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:rivin-figure-eight" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Critical.PantsCluster.native_two_cusp_figureEight, WP.Critical.PantsCluster.figureEightClassics_of_native_pants")
%%%
source := { document := "paper-v5", spans := #[{ page := "77", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Two-cusp figure-eight length", text := some { path := "source/arxiv-v5/14c-critical-spectrum.tex", startLine := 100, endLine := 103 } }] }
%%%

*Two-cusp figure-eight length.*

The figure-eight around both cusps of $`P_s` has length $`2\operatorname{arccosh}(2+\cosh(s/2))`.

*Parameters and scope.* s>0; primitive figure-eight and waist count separately even if lengths coincide.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. On the actual positive-boundary two-cusp pants the primitive non-waist word has length 2 arcosh(2+cosh(ℓ/2)). Transport to the original physical cluster family uses the previously registered marking, boundary trace and pants uniqueness.

*Literature.* [Rivin — Theorem1.3 eq(1), independently checked; specialize lengths(a,b,c)=(0,0,s)](https://arxiv.org/abs/0901.2543v4)
:::

:::proof "v5:ext:rivin-figure-eight"

Imported classical input; the local paper specialization is proved separately.

:::

:::theorem "v5:ext:patterson-sullivan-cusp" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Spectral.FunnelSpectrumComplete.original_literal_funnel_exponent_and_bottom, WP.V5.Spectral.FunnelSpectrumComplete.original_literal_funnel_exponent_and_ground")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Critical exponent relation and cusp lower bound", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 29, endLine := 38 } }] }
%%%

*Unnumbered — Critical exponent relation and cusp lower bound.*

For the geometrically finite non-elementary infinite-area Fuchsian group of a two-cusp funnel surface, the parabolic cusp theorem gives delta>1/2 and infinite coarea gives delta<1; the bottom spectral parameter satisfies lambda0=delta(1-delta) and is an L2 eigenvalue.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial proof depended on unproved inputs. For every positive physical waist, one canonical complete funnel group supplies the exact Poincare critical exponent and actual closed Laplacian. The strict exponent range and beta=delta(1-delta) use the registered Soares estimates and Patterson–Sullivan theorem. The full eigenvalue and multiplicity application uses the existing ordinary small-eigenvalue inputs and the marked bordered WP source. The formal type constructs the canonical funnel family internally.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Target cites Beardon cusp theorem, Patterson, and Sullivan Theorems2.17/2.21. Exact source condition/theorem matching beyond the quoted target-paper locators still needs independent primary-source checking; do not register a stronger theorem from this description. — Exact independent locator/complete applicability still pending; source usage is verified
:::

:::proof "v5:ext:patterson-sullivan-cusp"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::theorem "v5:ext:bmm-small-spectrum" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — BMM small-spectrum bound", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 38, endLine := 41 } }] }
%%%

*Unnumbered — BMM small-spectrum bound.*

For a complete hyperbolic surface of finite type with negative finite Euler characteristic, infinite area, and compact weakly convex boundary (possibly empty), the number of L2 eigenvalues is at most minus its Euler characteristic, with multiplicity. In particular the boundaryless two-cusp one-funnel surface, Euler characteristic -1, has at most one such eigenvalue.

*Formalization boundary.* Task2 BLOCKED: Actual two-cusp one-funnel metric/L2 operator, its bottom beta defined spectrally, and the same geometric group/zeta normalization. The explicit orbit set and actual Hecke exponent do not by themselves construct this spectrum.

*Literature.* [Ballmann–Matthiesen–Mondal, arXiv:1506.06541v1, Theorem1.5 and Corollary1.6; original PDF p3; local bmm.txt lines113–141. — Primary PDF checked](https://arxiv.org/abs/1506.06541v1)
:::

:::proof "v5:ext:bmm-small-spectrum"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::theorem "v5:ext:schulze-spectral-continuity" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Schulze spectral continuity away from essential spectrum", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 41, endLine := 46 } }] }
%%%

*Unnumbered — Schulze spectral continuity away from essential spectrum.*

For a degenerating marked geometrically finite hyperbolic family in the augmented-graph parameter space, the cut-off resolvent in Re z>1/2 varies strongly continuously away from poles; the trace-class regularized resolvent difference has continuous trace. Isolated subthreshold spectral branches can be tracked with their multiplicities through a pinching degeneration.

*Formalization boundary.* Task2 BLOCKED: Actual two-cusp one-funnel metric/L2 operator, its bottom beta defined spectrally, and the same geometric group/zeta normalization. The explicit orbit set and actual Hecke exponent do not by themselves construct this spectrum.

*Literature.* [Schulze arXiv:math/0410434v1 Theorem2.14 and spectral argument used with Theorem3.21; original PDF pp28–29 and47. Application to the unique beta(s) and its pinched zero eigenvalue remains a paper-specific obligation. — Primary PDF checked](https://arxiv.org/abs/math/0410434v1)
:::

:::proof "v5:ext:schulze-spectral-continuity"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::proposition "v5:eq:critical-weighted-distribution" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ActualDistribution.original_critical_weighted_distribution") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "80", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-weighted-distribution", citation := "15.9 — Weighted quadratic distribution and positive exceptional measure", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 28, endLine := 57 } }] }
%%%

*15.9 — Weighted quadratic distribution and positive exceptional measure.*

$`\omega_1`, $`\omega_{j,n}` and $`W_i` of the orbital expansion.

Write $`\eta_2` for Huang's positive exceptional measure and
$`\mathscr T_2` for his weighted distribution. Their construction
(Lemma (source rev:lem-huang-exceptional)) is as follows. For each $`n\ge1`
the functional $`\mathscr K_n(q)=\omega_{2,n}(xq)` on polynomials $`q`
extends uniquely to a distribution supported in $`[0,a]` of order at most
$`m=2D_0+2`, where $`D_0` is the exponent in the coefficient bound of
Lemma (source rev:lem-huang-coefficients), and
$`|\mathscr K_n(\varphi)|\le K_f(n+1)^2\|\varphi\|_{C^m([0,a])}`. Taking
the second difference in $`n` of the quadratic identity
(source rev:eq-huang-quadratic-p) gives
$$`
 \mathscr T_2=\mathscr K_3-2\mathscr K_2+\mathscr K_1,\qquad
 \mathscr T_2(q)=W_2(xq),\qquad
 |\mathscr T_2(\varphi)|\le38K_f\|\varphi\|_{C^m([0,a])}.
`
The restriction of $`\mathscr T_2` to $`(1,\infty)`, divided by the
coordinate $`x`, is a positive Radon measure $`\eta_2` on $`(1,a]`:
$$`
 \mathscr T_2(x^{j-1})=\Lambda_2(h^{*j}),\quad j\ge1,
 \qquad \mathscr T_2=x\eta_2\quad\hbox{on }(1,a].
`
Here $`\Lambda_2` is the coefficient of $`\binom n2` in the first
orbital correction (source rev:eq-huang-quadratic), so that
$`W_2(p)=\Lambda_2(H_p)` and $`H_{x^j}=h^{*j}`. Huang's construction
allows $`\eta_2` to have an atom at $`a`, and his
\[HuangGap, Theorem 6.11\] is stated for tests that may be nonzero at
$`a`; Proposition (source prop:critical-identification) below shows that no
such atom is present; Huang's argument does not by itself exclude it.

*Parameters and scope.* Every integer j>=1; T2(x^(j-1))=Lambda2(h^\{\*j\}), and T2=x eta2 on(1,a\]; finite order m=2D0+2; eta2 positive Radon but endpoint atom at a remains allowed.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The actual same-geometry Huang coefficient gives the order-controlled weighted distribution on the printed compact support, the exact quadratic identity for each power, and the positive weighted exceptional Radon measure. Four previously recorded classical inputs remain.
:::

:::proof "v5:eq:critical-weighted-distribution" (uses := "v5:rev:lem-huang-exceptional")

Restates Huang weighted extension and exact quadratic second difference J.11; it does not exclude an endpoint atom.

:::

:::theorem "v5:ext:schulze-regularized-zeta" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "81", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Schulze regularized zeta continuity and compact bounds", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 185, endLine := 235 } }] }
%%%

*Unnumbered — Schulze regularized zeta continuity and compact bounds.*

In Schulze augmented-admissible-graph family with zero lengths allowed, the Selberg zeta divided by its edge-cylinder factors varies continuously locally uniformly on Re z>1/2. After also removing the product over all subquarter eigenvalue factors, this quotient has uniform positive lower and finite upper bounds for a compact spectral set and a relatively compact parameter family.

*Formalization boundary.* Task2 BLOCKED: Actual two-cusp one-funnel metric/L2 operator, its bottom beta defined spectrally, and the same geometric group/zeta normalization. The explicit orbit set and actual Hecke exponent do not by themselves construct this spectrum.

*Literature.* [Schulze arXiv:math/0410434v1, Theorems3.18 and3.21, Section1.4 and Lemma3.22; original PDF pp44,47–48. The graph and factors for this paper are verified in Lemma15.4, not asserted by this general input. — Primary PDF checked](https://arxiv.org/abs/math/0410434v1)
:::

:::proof "v5:ext:schulze-regularized-zeta"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::theorem "v5:ext:bjp-zeta-spectrum" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "82", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — BJP divisor of Selberg zeta in the spectral half-plane", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 230, endLine := 235 } }] }
%%%

*Unnumbered — BJP divisor of Selberg zeta in the spectral half-plane.*

On a geometrically finite torsion-free hyperbolic surface, in Re z>1/2 the zeros of the oriented-primitive Selberg zeta are precisely the L2 eigenparameters z with lambda=z(1-z), with the eigenvalue multiplicities. The general divisor theorem has topological zeros at nonpositive integers and poles at 1/2 minus nonnegative integers; none lies in this open half-plane.

*Formalization boundary.* Task2 BLOCKED: Actual two-cusp one-funnel metric/L2 operator, its bottom beta defined spectrally, and the same geometric group/zeta normalization. The explicit orbit set and actual Hecke exponent do not by themselves construct this spectrum.

*Literature.* [Borthwick–Judge–Perry, arXiv:math/0310364v2, Theorem1.1 and Section4 Euler product; original PDF p1 and pp9–10; local bjp.txt. — Primary PDF checked](https://arxiv.org/abs/math/0310364v2)
:::

:::proof "v5:ext:bjp-zeta-spectrum"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::theorem "v5:ext:cauchy-distribution-jump" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.CauchyRepresentation, WP.V5.Task2.CriticalMoving.compact_distribution_cauchy_jump")
%%%
source := { document := "paper-v5", spans := #[{ page := "83", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Cauchy-transform jump for compact distributions", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 337, endLine := 344 } }] }
%%%

*Unnumbered — Cauchy-transform jump for compact distributions.*

For a compactly supported distribution T on the real line, the distributional difference of the upper and lower boundary values of its Cauchy transform v->T((v-x)^-1) is -2pi i T. Hence if that transform continues holomorphically through an open real interval, T vanishes there. The statement includes endpoint delta masses and their derivatives.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial registration recorded the statements before their proofs. Uses Mathlib TestFunction and actual continuous-linear Distribution. The transform is specified by a literal compact cutoff/resolvent pairing. Its existence, jump and holomorphic-continuation implication are conclusions, not fields that assume the paper identification.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Source14e337–344 proves/justifies this by Poisson approximate identity; exact independent reference not cited. Treat as a classical-analysis verification obligation until a textbook locator or proof is supplied. — Exact independent locator/complete applicability still pending; source usage is verified
:::

:::proof "v5:ext:cauchy-distribution-jump"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::theorem "v5:ext:self-adjoint-spectral-projection" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Spectral.GenericSelfAdjointGapClassical.gap_coercivity")
%%%
source := { document := "paper-v5", spans := #[{ page := "85", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Spectral projection error from an operator residual", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 216, endLine := 231 } }] }
%%%

*Unnumbered — Spectral projection error from an operator residual.*

Let A be self-adjoint on a complex Hilbert space and P a spectral projection. If beta has distance at least b>0 from the spectrum on the complementary reducing subspace, then every f in Dom A satisfies norm((I-P)f)<=norm((A-beta)f)/b. This applies to complements containing the zero mode and continuous spectrum.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact unbounded self-adjoint residual coercivity needed in the original critical and occupied-bin applications is proved using the same operator resolvent and complementary restriction. Its Lean proof uses only the standard axioms.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Used explicitly through the spectral theorem at14f216–231 and appQ629–633. Generic exact classical text locator not supplied by source; library search found only bounded/finite-dimensional pieces, not a direct actual unbounded Laplacian realization. — Exact independent locator/complete applicability still pending; source usage is verified
:::

:::proof "v5:ext:self-adjoint-spectral-projection"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::theorem "v5:ext:huang-subcritical-gap" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "86", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Huang gap convergence criterion", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 299, endLine := 303 } }] }
%%%

*Unnumbered — Huang gap convergence criterion.*

For WP random finite-area surfaces with n(g)>=1 as genus tends to infinity, the positive gap with threshold convention1/4 converges in probability to1/4 if and only if n/sqrt(g) tends0.

*Parameters and scope.* All sequences n(g)>=1; original normalized WP law and complete positive spectrum,including residual; gap removes constants.

*Formalization boundary.* Task2 BLOCKED: Actual common self-adjoint L2 Laplacian and domain, all positive discrete multiplicities, residual/cuspidal split and normalized WP law. Existing SpectralGeometry only has an abstract Option sequence and is not this representation.
:::

:::proof "v5:ext:huang-subcritical-gap"

Huang arXiv:2611.01477v1 Theorem1.1 and Corollary6.15; the new paper invokes the full equivalence at14f299–303.

:::

:::theorem "v5:ext:soares-hecke-exponent" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "87", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Hecke critical exponent monotonicity and asymptotic", text := some { path := "source/arxiv-v5/14m-moving-edge.tex", startLine := 20, endLine := 46 } }] }
%%%

*Unnumbered — Hecke critical exponent monotonicity and asymptotic.*

For the Hecke group generated by z+w and -1/z, w>=2, the exponent d is strictly decreasing and Lipschitz, d(2)=1, d(w)>1/2 for finite w, limit d=1/2. As w grows, d(w)=1/2+1/w+O(w^-2 log w). Its index-two torsion-free subgroup generated by z+w and z/(1-wz) gives two cusps and one funnel.

*Formalization boundary.* Task2 BLOCKED: The numerical actual Hecke exponent input is stated and independently source-verified but deferred. The full source span additionally needs the same index-two torsion-free surface uniformization, waist and bottom-eigenvalue identification, and derived profile conclusions. These are not supplied by the scalar exponent declaration.

*Literature.* [Soares arXiv:2005.11808v1, equation(9), Theorem1.9, Sections1/3 and equations(1),(6)–(7); original PDF pp1,3,6,16. Identifying its waist with this paper s is the separate trace computation in the paper. — Primary PDF checked](https://arxiv.org/abs/2005.11808v1)
:::

:::proof "v5:ext:soares-hecke-exponent"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::proposition "v5:ext:sw-cheeger" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "91", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Analytic versus connected geodesic Cheeger constant", text := some { path := "source/arxiv-v5/14g-supercritical-spectrum.tex", startLine := 192, endLine := 201 } }] }
%%%

*Analytic versus connected geodesic Cheeger constant.*

For a complete noncompact hyperbolic surface of finite area, H/(1+H)<=h<=H, where H infimizes length/smaller area over separating geodesic multicurves with two connected complementary components. The reduction from arbitrary disconnected partitions to connected cuts used in our proof is recorded separately.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The same-sample geodesic gap ratio is proved in probability. The actual BV upper comparison h\_BV <= H\_geo is proved on the same source quotient. The unfinished analytic comparison is the same-source lower bound H\_geo/(1 + H\_geo) <= h\_BV for finite H\_geo, together with the smooth/BV infimum identification to read h\_BV as the paper’s analytic Cheeger constant. The complete-surface straightening and relaxed-perimeter recovery overlap with the frozen M.1 geometry; the full bordered M.1 statement remains separately paused. Required definitions: Exact same-quotient Cheeger comparison and smooth/BV identification

*Literature.* [Shen and Wu, arXiv:2203.15681v4, Section 2.6 and Proposition 13, PDF pp.10-11. This extends the compact statement of Mirzakhani Proposition 4.7. — precise source statement inspected](https://arxiv.org/pdf/2203.15681v4)
:::

:::proof "v5:ext:sw-cheeger"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:bmp-cuspidal-residual" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "94", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Orthogonal cuspidal/residual spectral decomposition", text := some { path := "source/arxiv-v5/14h-dense-spectrum.tex", startLine := 227, endLine := 231 } }] }
%%%

*Orthogonal cuspidal/residual spectral decomposition.*

For a complete finite-area torsion-free hyperbolic surface, L^2=C orthogonal-direct-sum E is Laplacian-invariant; E decomposes as residual R plus n continuous Eisenstein components. R consists of finitely many levels in \[0,1/4), while each continuous component has spectrum \[1/4,infinity). Thus below 1/4 each full eigenspace is the orthogonal sum of cuspidal and residual parts. Cuspidal eigenfunctions have identically zero cusp constant Fourier coefficients.

*Parameters and scope.* For a complete finite-area torsion-free hyperbolic surface, L^2=C orthogonal-direct-sum E is Laplacian-invariant; E decomposes as residual R plus n continuous Eisenstein components. R consists of finitely many levels in \[0,1/4), while each continuous component has spectrum \[1/4,infinity). Thus below 1/4 each full eigenspace is the orthogonal sum of cuspidal and residual parts. Cuspidal eigenfunctions have identically zero cusp constant Fourier coefficients. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: Actual width-one chart pullbacks satisfy Fubini on every positive height and are independent of the L² representative. The actual spectral counts add full multiplicities once the cusp and residual eigenspaces split. The actual zero-constant-term subspace is closed. Prove that each eigenspace below the quarter threshold is the join of its actual cuspidal and residual eigenspaces. The exact remaining type is recorded in docs/STAGE1\_V5\_ACTUAL\_CUSP\_SPLIT.md. Required definitions: The actual zero-constant-term subspace is closed. Prove that each eigenspace below the quarter threshold is the join of its actual cuspidal and residual eigenspaces. The exact remaining type is recorded in docs/STAGE1\_V5\_ACTUAL\_CUSP\_SPLIT.md.

*Literature.* [Ballmann, Mondal and Polymerakis, arXiv:2512.19248v1, Section 3.3, eq.(3.21), Theorem 3.22, PDF pp.8-9; compare Sections 1 and 4 for pseudo-Laplacian form domains. — precise source statement inspected](https://arxiv.org/pdf/2512.19248v1)
:::

:::proof "v5:ext:bmp-cuspidal-residual"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:eq:regularized-exact-heat" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Geometry.ActualOrientedPrimitive.Primitive, WP.Geometry.ActualOrientedPrimitive.reverse_ne, WP.Geometry.ActualOrientedPrimitive.card_fiber, WP.Geometry.ActualOrientedPrimitive.orientedRepetition, WP.Geometry.ActualOrientedPrimitive.positive_power_traversal_variation, WP.Geometry.ActualOrientedPrimitive.rawRepresentative_trace, WP.Geometry.ActualOrientedPrimitive.full_oriented_heat, WP.Geometry.ActualOrientedPrimitive.actual_selberg_heat_oriented, WP.V5.Stage1.RegularizedHeat.SignedIntegrals.exists_actual_compact_oriented_heat_pair, WP.V5.Stage1.RegularizedHeat.WeightedJordan.uniform_actual_intrinsic_jordan_heat_v12") (uses := "v5:def:surface-area, v5:eq:regularized-heat-functions, v5:eq:regularized-measure, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "98", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-exact-heat", citation := "19.14 — The exact geometrically regularized heat trace", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 102, endLine := 105 } }] }
%%%

*19.14 — The exact geometrically regularized heat trace.*

For every cofinite surface and complex time with positive real part, $`\mathcal R_X(z)=\operatorname{area}(X)k_{\mathbb H}(z)+\mathcal O_X(G_z)`. The orbital sum uses oriented primitive classes and all repetitions; all parabolic terms carry $`e^{-z/4}`.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The same particular actualNNRealPair representing (19.9) has BOTH complex heat integrals absolutely integrable for every Re(z)>0; their difference equals actual area times k\_H plus the full genuine ORIENTED primitive and all-positive-repetition series of (19.14). Oriented classes are the quotient of actual raw axes by deck conjugacy only; inversion is an actual free involution, the forgetful fibers have exactly two elements, and the 1/(2sinh) series equals the existing 1/sinh unoriented series. Actual group powers, whole projected traces and traversal lengths are proved, and the full sum is absolutely convergent with the original summation order. The heat functional here uses this fixed actual Radon pair; no assertion of a general noncompact-test functional on every abstract signed class or arbitrary representative is made. The same actual free discrete cofinite SL(2,R) quotient, closed differential graph, width-one cusp atlas and identified actual Eisenstein family are retained. Graph single-valuedness and EisensteinIdentification are explicit classical realization premises, not a constructed common spectral realization. The only ordinary inputs in the complete TYPE/VALUE closure are the already reviewed actual Selberg heat identity, positive-cusp critical scattering theorem and actual Laplacian nonnegativity. No new paper estimate, arbitrary trace function or desired-result field is assumed.  Existence and uniqueness of the signed functional are now proved in public theorem types that bind the measure and representative before ALL tests/times. The exact actualNNRealSigned/Pair are the proof witnesses. Classical local-finiteness proof payloads are thus kept in the proof, with no unproved premise or actual object replaced; the unchanged strict collector rejects proof-payload-dependent types. The initial rejected association attempt is retained as evidence. The SAME signed source now has a unique mutually singular local Radon Jordan pair. Both Jordan parts have every positive-real-part complex heat test L1, and their difference equals the full original spectral heat and full oriented orbital formula. The former representative-specific and unimplemented-local-Jordan limitations are superseded by this actual construction; no globally finite SignedMeasure or common spectral realization is claimed.

*Literature.* [HJLCounting — Proposition5.1, arXivmath/9412221v1, PDF p.12 — Primary spectral realization checked: discrete sum, negative logarithmic derivative, digamma, log2, threshold correction, all with exp(-t/4). Complex-time continuation requires analytic extension.](https://arxiv.org/pdf/math/9412221v1) [HTMany — Equation(3.1)](https://arxiv.org/html/2410.06093v2)
:::

:::proof "v5:eq:regularized-exact-heat"

Classical regularized trace formula in the HJL Proposition 5.1 / HTMany (3.1) normalization.

:::

:::theorem "v5:ext:selberg-simple-zero" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_selberg_complex_continuation, WP.V5.Stage1.RegularizedHeat.actual_oriented_selberg_complex_local_continuation")
%%%
source := { document := "paper-v5", spans := #[{ page := "98", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Selberg continuation and the zero at one", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 37, endLine := 56 } }] }
%%%

*Selberg continuation and the zero at one.*

The cofinite-surface Selberg product in the paper convention admits continuation and has a simple zero at s=1. The orientation/conjugacy convention must match the heat trace; an unoriented square-root convention cannot be substituted silently.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial proof depended on unproved inputs. The original finite-area WP surface has the correctly oriented complex continuation through one with a simple zero. The generic analytic bridge is standard-only with the stated fixed-source bounds; the native source derives them from its registered heat and spectrum.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Paper cites Hejhal, Efrat and Borthwick–Judge–Perry, but gives no precise theorem for this oriented normalization. Exact locator/normalization acceptance remains pending.
:::

:::proof "v5:ext:selberg-simple-zero"

Independent input; no proof of the paper-specific application is asserted.

:::

:::proposition "v5:ext:tight-transform" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "162", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Budd–Zonneveld tight transform", text := some { path := "source/arxiv-v5/appF-tight-proofs.tex", startLine := 83, endLine := 91 } }] }
%%%

*Budd–Zonneveld tight transform.*

The tight free energy satisfies $`\widetilde F_g[\nu,\mu]=2^{3g-3}G_g(0;\tau_0,\tau_1,\ldots)` with $`\tau_k=t_k[\nu]+\delta_{k,1}-2^{1-k}M_{k-1}[\mu]`.

*Parameters and scope.* The normalization conversion R=Y/P,Mj=P^jX^(j+1) and external insertion factors are proved locally, not assumed as a paper theorem.

*Formalization boundary.* Task2 BLOCKED: Need BZ classical weighted transform realization for the common actual tight volumes.

*Literature.* [BZ — Proposition12, eqs69–70 independently checked; Theorem4 genus0 base](https://arxiv.org/html/2307.04708#S3.SS3)
:::

:::proof "v5:ext:tight-transform"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:tight-integration" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "165", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Tight multicurve integration", text := some { path := "source/arxiv-v5/appF-tight-proofs.tex", startLine := 344, endLine := 348 } }] }
%%%

*Tight multicurve integration.*

The tight WP integral of an orbit length statistic is $`C_\Gamma\int x_1\cdots x_k f(\mathbf x)T(\mathbf x)d\mathbf x`, where $`T` sums component tight-volume products over assignments of fillable cusp labels. One has $`C_\Gamma\le1`, and $`C_\Gamma=2^{-k}` for connected filled complement.

*Parameters and scope.* Protected boundaries remain distinct from fillable cusps. Ordered tuples; no k! divisor. Ordinary differentiation cannot add a protected cusp.

*Formalization boundary.* Task2 BLOCKED: Need the classical BL integration theorem on the same actual tight geometric locus.

*Literature.* [BL — Proposition3.2 independently checked](https://arxiv.org/html/2506.02611v3#S3)
:::

:::proof "v5:ext:tight-integration"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:tight-geometry" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "166", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Deterministic tight-curve surgery", text := some { path := "source/arxiv-v5/appF-tight-proofs.tex", startLine := 381, endLine := 398 } }] }
%%%

*Deterministic tight-curve surgery.*

With a lower bound on the scaled tight systole, curve surgery extends a marked tuple in a bounded window with an intersection defect to a separating tight multicurve with bounded size and lengths, retaining the marked tuple. A shorter systole either adds a disjoint short curve or gives the same separating extension. Bounds depend only on the window, systole bound and tuple size, and work at any positive scale.

*Parameters and scope.* Only deterministic constructions are imported, not BL near-critical Boltzmann probability conclusions. Exact marked-tuple retention and bounded-multiplicity extraction still need checking before any admission.

*Formalization boundary.* Task2 BLOCKED: Need actual surgery/length subadditivity construction realizing this classical interface.

*Literature.* [BL — §5.1; proofs Propositions5.2–5.3 and Theorem1.2,§5.2](https://arxiv.org/html/2506.02611v3#S5)
:::

:::proof "v5:ext:tight-geometry"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:shen-wu-volumes" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.shenWu_volume_upper, WP.External.shenWu_volume_critical_lower")
%%%
source := { document := "paper-v5", spans := #[{ page := "167", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Critical-scale volume envelopes", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 57, endLine := 76 } }] }
%%%

*Critical-scale volume envelopes.*

For $`d=2a-2+b\ge1`, $`V_{a,b}\le C(4\pi^2)^{d-1}\Gamma(d)/\sqrt d`. If $`n=O(\sqrt g)` and $`h_n=2g-2+n`, then $`V_{g,n}\ge c_0(4\pi^2)^{h_n-1}\Gamma(h_n)/\sqrt{h_n}`.

*Parameters and scope.* Component constant universal; published d≥2 extended to d1 using V03,V11. Parent lower constant depends only on fixed n≤M√g envelope; not a genus-ratio limit.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. Proved numerical WP volume model estimates, conditional on original PsiTheory classical roots. Actual geometric WP transfer uses the common intersection-volume realization.

*Literature.* [SW — Lemmas18–19 independently checked](https://arxiv.org/html/2203.15681v4#S3.SS1)
:::

:::proof "v5:ext:shen-wu-volumes"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:thick-thin-packing" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "168", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Thick–thin and hyperbolic packing primitives", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 133, endLine := 144 } }] }
%%%

*Thick–thin and hyperbolic packing primitives.*

A hyperbolic surface of bounded area has a uniformly bounded separated net in its fixed Margulis thick part. Orbit points above a thick point are uniformly separated; ball packing bounds based loops of bounded length. Thin-only primitive geodesics are cores. Doubling across geodesic boundary preserves lengths and primitivity.

*Parameters and scope.* Exact textbook locators and doubling/primitivity compatibility pending; do not replace bounded primitive count by an external assumption.

*Formalization boundary.* Task2 BLOCKED: Construct and prove the classical fields on actual finite-area hyperbolic surfaces; do not substitute a metric-free count interface.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:thick-thin-packing"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:mp-segment-separation" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "169", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Short segment separation input", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 164, endLine := 178 } }] }
%%%

*Short segment separation input.*

If geodesic segments $`I,J` share endpoints, meet transversely at one endpoint, $`I` lies on a closed geodesic of length at most $`L`, and their loop is nonperipheral, then $`\ell(I)+\ell(J)\ge c(L)>0`.

*Parameters and scope.* Closed-source MP fact applies to nonperipheral loop; cusped extension and peripheral/cusp excursions are local new claims.

*Formalization boundary.* Task2 BLOCKED: Separate the verified nonperipheral comparison from the new peripheral/cusp-excursion argument before attaching the external MP label.

*Literature.* [MP — Lemma4.4 and proof Proposition4.5; nonperipheral adaptation must be checked](https://arxiv.org/abs/1710.09727v2)
:::

:::proof "v5:ext:mp-segment-separation"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:short-filling" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Stage1.NonsimpleArea.exists_single_curve_piece_fullFilling, WP.V5.Stage1.NonsimpleArea.exists_original_single_curve_family_fullFilling")
%%%
source := { document := "paper-v5", spans := #[{ page := "169", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Short-curve filling construction", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 213, endLine := 220 } }] }
%%%

*Short-curve filling construction.*

A nonsimple primitive geodesic of length at most $`L` fills a supporting subsurface with total geodesic boundary length at most $`2L` and area at most $`4L`, by filling disks/peripheral disks and tightening essential boundary classes.

*Parameters and scope.* Does not include the new cusped-tuple intersection bound or expectation-level recording multiplicity.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. Exact source single-curve conditional result: SAME complete SingleCurvePieceData and original ambient-compatible family carry the formal perimeter≤2\*length and physical area≤4\*length, region/boundary/minimality and literal FullFilling. Both existential TYPEs are clean; proofs retain exactly nine registered ordinary inputs. Normal ambient geometric/WP interfaces remain explicit. The source node excludes tuple intersection and expectation multiplicity; recording/classification and normalized-carrier synthesis are separate unchanged open targets.

*Literature.* [Hide — Definition4.10 and Lemma4.11](https://arxiv.org/abs/2107.14555v4)
:::

:::proof "v5:ext:short-filling"

Imported classical input; the local paper specialization is proved separately.

:::

:::proposition "v5:ext:mz-zero-density-cusp-ratio" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.ShortCurves.mz_zero_density_uniform_cusp_ratio")
%%%
source := { document := "paper-v5", spans := #[{ page := "170", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — MZ zero-density cusp ratio", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 271, endLine := 276 } }] }
%%%

*MZ zero-density cusp ratio.*

$`V_{g,j+1}/V_{g,j}\sim8\pi^2g` for the required cusp shifts when $`n=o(g)`.

*Parameters and scope.* g→∞,n=o(g); j fixed-shifted cusp indices≤n. MZgenus bound alone is one-sided.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The exact original public statement and specified same-family geometric interfaces are retained. The complete numerical or actual curve-integral proof is checked separately in audit/v5/short-curves-complete; it uses no new classical admission or desired statistical premise. Where present, the only inherited proof roots are GIKM and shared closed-kappa positivity. The common concrete DM/WP, cut and tight-geometry realizations remain explicit ordinary implementation obligations.

*Literature.* [MZ — Lemma5.1(ii); SW Lemma15 displays precise error](https://arxiv.org/abs/1112.1151)
:::

:::proof "v5:ext:mz-zero-density-cusp-ratio"

Imported classical input; the local paper specialization is proved separately.

:::

:::theorem "v5:ext:huang-canonical-coefficients" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "172", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Original canonical orbital coefficients and quadratic first correction", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 89, endLine := 122 } }] }
%%%

*Unnumbered — Original canonical orbital coefficients and quadratic first correction.*

$`\Omega(H)=\int_0^\infty\sum_{\nu\ge1}\frac{2\sinh^2(\ell/2)}{\sinh(\nu\ell/2)}
H(\nu\ell)\,d\ell` \[HuangGap, (3.20)\]. By
\[HuangGap, Theorems 3.5 and 4.8\] there are linear functionals
$`\kappa_{j,n}`, $`j\ge1`, on such tests, independent of $`g`, of the
truncation order $`R` and of the support cutoff $`T`, such that
$`\mathbb E_{g,n}\mathcal O_H=\Omega(H)+\sum_{j=1}^Rg^{-j}\kappa_{j,n}(H)
+(\text{remainder})` under Huang's genus thresholds;
(source eq:critical-orbital-remainder) asserts the same expansion, with
the same $`\kappa_{j,n}`, on the present envelope. By
\[HuangGap, Proposition 3.8\],
$$`
 \kappa_{1,n}=\Lambda_0+n\Lambda_1+\binom n2\Lambda_2
`
with linear functionals $`\Lambda_i` independent of $`n`; $`\Lambda_2` is
the functional (source eq:critical-orbital-identity). For a polynomial
$`p(x)=\sum_{t\ge1}a_tx^t` put
$$`
\begin{gathered}
 H_p=\sum_{t\ge1}a_th^{*t},\qquad
 \mathcal O_X(p)=\mathcal O_{H_p}(X),\qquad
 \omega_{1,n}(p)=\omega_1(p)=\Omega(H_p),\\
 \omega_{j,n}(p)=\kappa_{j-1,n}(H_p)\quad(j\ge2),\qquad
 W_i(p)=\Lambda_i(H_p)\quad(0\le i\le2),
\end{gathered}
`
so that $`\widehat{H_p}=p\circ f`, $`\operatorname{supp}H_p\subset[-LQ,LQ]`
when $`\deg p\le Q`, $`\|h^{*t}\|_\infty\le\|h\|_\infty`, and
(source rev:eq-huang-quadratic) reads
$$`
 \omega_{2,n}=W_0+nW_1+\binom n2W_2 .
`
These are \[HuangGap, (3.43), (3.56) and (6.55)\]. The leading
coefficient $`\omega_1` does not depend on $`n`
\[HuangGap, Proposition 5.1\].

*Parameters and scope.* Linear functionals kappa\_j,n independent of genus,support cutoff,order; kappa\_1,n=Lambda0+n Lambda1+binom(n,2)Lambda2; same literal coefficient family must be retained in every later envelope.

*Formalization boundary.* Task2 BLOCKED: The existing composite target additionally contains linearity, kappa1=Lambda0+nLambda1+choose(n,2)Lambda2 and Fourier/polynomial dictionary clauses. No whole association follows from uniqueness alone. Reviewed component producers exist on the actual specified objects. Ordinary common realizations remain uninstantiated; no entire target is claimed from these components.
:::

:::proof "v5:ext:huang-canonical-coefficients"

Huang v1 Theorems3.5/4.8 construct coefficients under the original additive genus domain; Proposition3.8 and(3.43),(3.56),(6.55),Proposition5.1 give the exact quadratic decomposition and leading n-independence. This does not give new-domain errors.

:::

:::lemma_ "v5:rev:lem-huang-envelope" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.EnvelopeProof.huang_volume_envelope_complete") (uses := "v5:def:huang-multiplier, v5:def:stable, v5:def:wp-volume, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "173", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-envelope", citation := "J.3 — Volume envelope", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 208, endLine := 220 } }] }
%%%

*J.3 — Volume envelope.*

Put $`A_0=4\pi^2`. There are absolute constants $`U\ge1`,
$`\beta_{\rm v}>0` and $`\kappa_{\rm v}>0` such that, for every stable
type $`(u,v)` of complexity $`c`, every $`g\ge2`, $`n\ge0`, and every
length vector $`\boldsymbol\ell`,
$$`
 V_{u,v}\le UA_0^{c-1}\frac{(c-1)!}{\sqrt c},\qquad
 V_{g,n}\ge\beta_{\rm v}A_0^{N}\frac{N!}{\sqrt g}
   \exp\Bigl(-\frac{\kappa_{\rm v}n(n+1)}{2g}\Bigr),\qquad
 V_{u,v}(\boldsymbol\ell)\le V_{u,v}\exp\Bigl(\tfrac12\sum_j\ell_j\Bigr).
`

*Parameters and scope.* Absolute U>=1,beta\_v,kappa\_v>0; all stable types c>=1,all g>=2,n>=0,length vectors nonnegative,N=2g+n-3,A0=4pi^2.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. All actual J.3 volume inequalities are proved on the same original volume family, with every stable surface including terminal types, every g≥2 and n≥0 in the lower envelope, and every nonnegative boundary vector. The two registered coefficient-volume inputs remain.
:::

:::proof "v5:rev:lem-huang-envelope"

Independent Huang v1 Lemma2.1; retain exp(-kappa\_v n(n+1)/(2g)) exactly. The paper-specific bounded loss is a separate new node.

:::

:::lemma_ "v5:rev:lem-huang-tail-skeleton" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.critical_actual_expected_count_of_native_bruin, WP.V5.Spectral.LiteralCompleteProof.huang_tail_skeleton_complete, WP.V5.Spectral.LiteralCompleteProof.tail_skeleton_with_actual_envelope") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-carriers, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "174", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-tail-skeleton", citation := "J.4 — Tail skeleton", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 230, endLine := 278 } }] }
%%%

*J.4 — Tail skeleton.*

Let $`(h_0,a_0,k)` be a carrier type of complexity $`m\ge1`, let $`R\ge0`,
$`r=R+1`, $`t=R+m+1\ge2`, $`D=\max(m,r)`, $`J=\lfloor N/(64\mathsf s)\rfloor`
and $`L_{\mathsf s}=\log(64\mathsf s)`, and let $`\Theta\ge1` be such that
the exponential in (source rev:eq-huang-envelope) is at least
$`\Theta^{-1}`. Assume
$$`
 g\ge128t\mathsf s,\qquad g\le N\le3g,\qquad N-D+1\ge g,
 \qquad J\ge t,\qquad N/(128\mathsf s)\le J\le N/2 .
`
Fix a pattern $`P` with $`b` blocks, so that $`b\le k\le m+2\le t+1`, and
put $`P_b=\Theta B^{b+2}\sqrt b\,(m-1)!` with an absolute constant
$`B\ge2`. Then:


-  every labeled weight satisfies
 $`W\le P_b\,\dfrac{\prod_iR_i!}{N!}\,\dfrac{n!}{a_0!\prod_ia_i!}`;

-  $`A_{\rm out}\le\mathfrak d+1`, the multinomial in (i) is
 at most $`\min\{\mathsf s^{\mathfrak d+1},(b+1)^n\}`, and the total weight at
 deficit $`\mathfrak d` is at most $`P_b\,b\,x_{\mathfrak d}`, where
 $`x_{\mathfrak d}=\mathsf s^{\mathfrak d+1}(\mathfrak d+3)^{2b}/\binom N{\mathfrak d}`;

-  (near sector) for $`D\le\mathfrak d<J` one has
 $`x_{\mathfrak d+1}/x_{\mathfrak d}\le e^2/63<1/2`, and the sum over
 $`D\le\mathfrak d\le J` is at most
 $`2P_b\,b\,(D+3)^{2b}D!\,g^{-D}\mathsf s^{D+1}`;

-  (deep sector) for $`b\ge2` the sum over $`\mathfrak d>J` is
 at most $`P_b(b+1)^n(N+1)^{2b}\binom NJ^{-1}`, and
 $`\binom NJ\ge(64\mathsf s)^J\ge\exp\bigl(NL_{\mathsf s}/(128\mathsf s)\bigr)`;
 for $`b=1` the deep sector is empty;

-  $`r\log g+n\log(b+1)+2b\log(N+1)\le F_t(g)
 :=4t\log g+\mathsf s\log(2t)+3t\log4`;

-  there are at most $`(4t)^{4t}` patterns, and
 $`B^{b+2}\sqrt b\,(m-1)!\le(Ct)^{3t}`,
 $`2b(D+3)^{2b}D!\le(2t)^{5t}`;

-  in the boundary version each of the bounds above acquires the
 factor $`(1+\Lambda)^ke^{\Lambda}`.

For the separating kernel, under (source rev:eq-huang-tail-hypotheses)
with $`t=r\ge1`: each zero-length summand of
(source rev:eq-huang-sep-tail-def) at deficit $`\mathfrak d` is at most
$`B\Theta\binom n{a_0}/(\mathfrak d\binom N{\mathfrak d})`; the sum at fixed
deficit is at most $`6B\Theta\mathsf s^{\mathfrak d+1}/\binom N{\mathfrak d}`,
with successive ratio at most $`1/63` for $`r\le\mathfrak d<J`, so the near
sector $`r\le\mathfrak d\le J` is at most $`12B\Theta\,r!\,g^{-r}\mathsf s^{r+1}`;
the deep sector $`\mathfrak d>J` is at most
$`B\Theta(g+1)2^n\binom NJ^{-1}`, and
$`\log\bigl(g^r(g+1)2^n\bigr)\le F_r(g)`; boundary lengths cost the factor
$`e^{x}`.

*Parameters and scope.* Every carrier complexitym>=1,R>=0,r=R+1,t=R+m+1>=2,D=max(m,r),J=floor(N/(64s)); Theta>=1 bounds inverse volume exponential; all five raw domain inequalities displayed in J.7 must hold. Separating version t=r>=1.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The original uniform expected low count now consumes the native Bruin detector on the same partition and source cut. The original threshold and C(n+1)^2/g are retained. The earlier signed envelope and the other original tail-skeleton clauses retain their registered ordinary hypotheses.
:::

:::proof "v5:rev:lem-huang-tail-skeleton" (uses := "v5:rev:lem-huang-envelope")

Huang proof-extracted steps(2.12)–(2.19),(4.19)–(4.24),(3.10)–(3.12). Factorial envelope,cusp-budget/counts,near ratio,deep capped factorial,pattern counts,boundary factors. Crucially no final quadratic-threshold deep absorption is in this conditional input.

:::

:::lemma_ "v5:rev:lem-huang-records" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.RecordsProof.native_source_fibre_control, WP.V5.Spectral.RecordsProof.original_huang_native_orbital_integrations, WP.V5.Spectral.RecordsProof.original_huang_native_retained_coefficient") (uses := "v5:def:huang-multiplier, v5:def:wp-volume, v5:rev:def-huang-carriers, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "174", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-records", citation := "J.5 — Retained records and orbital integration", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 316, endLine := 419 } }] }
%%%

*J.5 — Retained records and orbital integration.*

(a) Graded shifted-volume error. There is an absolute
$`C\ge2` such that, for integers $`J_{\rm loc},H_0\ge0` and
$`\mathfrak d\ge1` with $`p=n+2H_0-\mathfrak d\ge1`, for
$`L_{\rm sh}=J_{\rm loc}+H_0+\mathfrak d+1`, $`0\le\ell\le p`,
$`\mathbf x\in[0,\infty)^\ell`, $`X=\sum_ix_i` and
$`g\ge[CL_{\rm sh}]^C\mathsf s`,
$$`
 \Bigl|\frac{V_{g-H_0,p}(\mathbf 0_{p-\ell},\mathbf x)}{V_{g,n}}
 -(8\pi^2)^{-\mathfrak d}g^{-\mathfrak d}
  \sum_{j=0}^{J_{\rm loc}}g^{-j}Q_j(\mathbf x)\Bigr|
 \le g^{-\mathfrak d-J_{\rm loc}-1}\mathsf s^{J_{\rm loc}+1}
     [CL_{\rm sh}]^{C(J_{\rm loc}+1)}(1+X)^{2J_{\rm loc}+2}e^{X/2},
`
where the $`Q_j=Q_j^{n,H_0,\mathfrak d;\ell}` are canonical functions
independent of $`g` and $`J_{\rm loc}`, with
$`|Q_j(\mathbf x)|\le\mathsf s^j[CL_{\rm sh}]^{Cj}(1+X)^{2j}e^{X/2}`. The
boundary expansion of $`V_{G,p}(\mathbf 0_{p-\ell},\mathbf x)/V_{G,p}`
through order $`J` holds for $`G\ge[C(J+1)]^C(p+1)`
\[HuangGap, Lemma 4.1\], and the handle-ratio and source thresholds
of \[HuangGap, Proposition 2.3\] used inside these lemmas are bounded
by $`[Ct]^C\mathsf s` whenever $`p\le n+3t` and the order is at most $`t`
\[HuangGap, proof of Proposition 4.7\]. In particular every retained-record
genus threshold used here from \[HuangGap, Section 4.1\] is of the form
$`[Ct]^C\mathsf s`.

(b) Small-volume prefactor. For a record $`e` of deficit
$`\mathfrak d`, without any genus condition,
$$`
\begin{gathered}
 A_e(\mathbf y)=J_P\,V_{h_0,a_0+k}(\mathbf 0_{a_0},\mathbf x)
 \frac{n!}{a_0!\,(n-A_{\rm out})!\prod_{i\ne*}a_i!}
 \prod_{i\ne*}V_{g_i,a_i+k_i}(\mathbf 0_{a_i},\mathbf x_{I_i}),\\
 |A_e(\mathbf y)|\le\mathsf s^{A_{\rm out}}
   [C(\mathfrak d+1)]^{C(\mathfrak d+1)}(1+\Lambda)^ke^{\Lambda-X_*/2}
\end{gathered}
`
\[HuangGap, (2.43), (4.13)\].

(c) Kernel errors. Let $`t=R+m+1`. For a record of
deficit $`\mathfrak d\le R` take $`J_{\rm loc}=R-\mathfrak d`; then
$`H_0\le t`, $`L_{\rm sh}=R+H_0+1\le2t` and $`p\ge k_*\ge1`. The product
of (source rev:eq-huang-shifted) and (source rev:eq-huang-record-prefactor)
has cusp power $`\mathsf s^{A_{\rm out}+J_{\rm loc}+1}\le\mathsf s^{R+2}`,
exponential factor $`e^{\Lambda}` and length power at most
$`k+2(R-\mathfrak d)+2\le2t`. Reconstruction of the large component
requires $`N>2R` and $`g>H_0`; unavailable cusp allocations are omitted
before any volume is evaluated. The sum over records of the retained
terms is Huang's canonical coefficient
$`\mathcal F^{h_0,a_0,k;P}_{j,n}` \[HuangGap, (2.45)\], and the full
nonnegative kernel
$$`
 F^{h_0,a_0,k;P}_{g,n}(\mathbf y)
 =J_P\,V_{h_0,a_0+k}(\mathbf 0_{a_0},\mathbf x)
  \sum\frac{n!}{a_0!\prod_ia_i!}
  \frac{\prod_iV_{g_i,a_i+k_i}(\mathbf 0_{a_i},\mathbf x_{I_i})}{V_{g,n}}
`
differs from $`\sum_{j=1}^Rg^{-j}\mathcal F^{h_0,a_0,k;P}_{j,n}` by at
most the sum of the record errors plus the boundary version of
$`\mathcal T^{h_0,a_0,k}_{g,n}(R)` for the pattern. The nonseparating
kernel $`U_{g,n}(x)=V_{g-1,n+2}(\mathbf 0_n,x,x)/V_{g,n}` is the product
of a scalar handle ratio and a boundary ratio and has no tail; its
expansion through order $`R` has error
$`g^{-R-1}\mathsf s^{R+1}[Cr]^{Cr}(1+x)^{2R+2}e^x` under
$`g\ge[Cr]^C\mathsf s`. The separating kernel splits into retained
endpoints $`\mathfrak d\le R`, treated by (source rev:eq-huang-shifted)
with $`H_0=h_0\le(\mathfrak d+1)/2` and the prefactor
$`\binom n{a_0}V_{h_0,a_0+1}(\mathbf 0_{a_0},x)
\le\mathsf s^{a_0}[C(\mathfrak d+1)]^{C(\mathfrak d+1)}e^{x/2}`, and the
omitted tail $`\mathcal S^{\ge R+1}_{g,n}(x)`.

(d) Integration. With $`K_{g,n}=U_{g,n}+S_{g,n}`, where
$`S_{g,n}` is the full ordered separating kernel,
$$`
 \mathbb E_{g,n}\mathcal O^{\rm simp}_H
 =\int_0^\infty\sum_{\nu\ge1}\frac{\ell^2H(\nu\ell)}{2\sinh(\nu\ell/2)}
   K_{g,n}(\ell)\,d\ell ,
`
and a kernel bound $`|k(\ell)|\le A(1+\ell)^de^{\ell}` gives
$`\bigl|\int_0^\infty\sum_{\nu\ge1}\frac{\ell^2k(\ell)H(\nu\ell)}
{2\sinh(\nu\ell/2)}\,d\ell\bigr|\le\frac{\zeta(3)}2AT^2(1+T)^de^T\|H\|_\infty`
\[HuangGap, Lemma 3.2 and (3.19)\]. For a carrier type with at least
one stable complementary component,
$$`
 \mathbb E_{g,n}\mathcal O^{h_0,a_0,k}_H
 =\frac1{k!}\sum_P\int_{(0,\infty)^{e_P}}
   \Psi^{h_0,a_0,k}_H(\mathbf x_P(\mathbf y))\,
   F^{h_0,a_0,k;P}_{g,n}(\mathbf y)\,d\mathbf y ,
`
where $`\Psi_H` is the fiber integral, over the carrier moduli space with
the prescribed boundary lengths, of the sum
(source rev:eq-orbital-functional) restricted to filling geodesics,
divided by the carrier volume; it satisfies
$`|\Psi_H|\le Cm(1+T)e^T\|H\|_\infty` and vanishes unless $`\Lambda\le2T`
and $`m\le2T/\pi`, and $`\operatorname{Leb}\{\Lambda_P\le2T\}\le(1+2T)^k`
\[HuangGap, (3.23), (3.25), (3.29), (3.33)\]. At fixed $`m` there are
at most $`(m+2)^2` carrier types and $`k\le m+2`. The vanishing rules
\[HuangGap, (3.32)\] identify the sum of the retained coefficients
over all types with $`\kappa_{j,n}` for every $`R` and $`T`. Apart from the
exclusion of carriers without stable complementary component, which
requires $`\pi(g-1+n/2)>T`, no statement in (d) involves a genus
condition.

*Parameters and scope.* Absolute C; shifted record local orderJloc,genus shiftH0,deficitd, p=n+2H0-d>=1, length count<=p. Threshold g>=\[C(Jloc+H0+d+1)\]^C(n+1),linear in cusp count; exact nonseparating/separating/retained data as displayed.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. In the printed g≥3 and n≥0 range, the original native short carrier fibre has its exact support and bound. The same WP geometry and the same measures give (J.14) and the individual carrier term (J.15), with the whole-sum length condition excluding carriers without an exterior. The native coefficient is identified with the actual canonical volume coefficient for all retained degrees and truncations. The already audited auxiliary boundary expansion, exact prefactor, intrinsic product, canonical separating and nonseparating volume asymptotics, repetition bound and type count prove the other three parts on this source. The previous low-genus extension lies outside the printed range. The ordinary analytic and geometric inputs are exact and already recorded.
:::

:::proof "v5:rev:lem-huang-records"

Independent Huang Lemmas4.1–4.2,Props3.4/4.7,Thm4.8 proof components; canonical coefficient sums,small-volume prefactor,retained errors and exact orbital integrations hold under their own linear thresholds. Omitting tails remains an additional input.

:::

:::lemma_ "v5:rev:lem-huang-trace" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.AmbientSpectral.actual_huang_borel_traces_basis_independent, WP.V5.AmbientSpectral.actual_original_compressed_polynomial_trace, WP.V5.AmbientSpectral.actual_original_removed_trace_with_leading_measure, WP.V5.Spectral.LeadingMeasure.original_leading_mu₀_variation_lt_five, WP.V5.Spectral.LeadingMeasure.original_huang_leading_mu₀_identity, WP.V5.Spectral.ActualTraceDeterministic.original_deterministic_trace_input, WP.V5.Spectral.LeadingMeasure.original_huang_leading_linear_bound, WP.V5.AmbientSpectral.actual_huang_borel_traces_of_native_bruin, WP.V5.AmbientSpectral.actualHuangBorelQuotientMultiplier_intertwines, WP.V5.AmbientSpectral.actual_original_geometric_trace_fourier_identity") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "176", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-trace", citation := "J.6 — Truncated positive trace", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 421, endLine := 482 } }] }
%%%

*J.6 — Truncated positive trace.*

Let $`X` be a complete hyperbolic surface of finite area with $`n\ge1`
cusps and no orbifold points, let $`A_X=f(\sqrt{\Delta_X-1/4})` be the
bounded self-adjoint operator with Laplace multiplier $`f(r(\lambda))`,
$`r(\lambda)=\sqrt{\lambda-1/4}` for $`\lambda\ge1/4` and
$`r(\lambda)=i\sqrt{1/4-\lambda}` for $`0\le\lambda<1/4`, so that
$`0\le A_X\le a`, the constant eigenfunction has $`A_X`-eigenvalue $`a`, and
the spectrum of $`\Delta_X` in $`[1/4,\infty)` is mapped into $`[0,1]`.
For $`Y>1` let $`C_b(Y)` be the width-one cusp regions above height $`Y`,
which are embedded and pairwise disjoint, let
$`X(Y)=X\setminus\bigcup_bC_b(Y)`, $`\chi_Y=\mathbf 1_{X(Y)}`, and fix
$$`
 Y_Q=3e^{LQ}\qquad(Q\ge1)
`
\[HuangGap, (5.23), (6.1)\]. Let $`p` be a real polynomial with
$`p(0)=0` and $`\deg p\le Q`.


-  The compression $`\chi_{Y_Q}p(A_X)\chi_{Y_Q}` is trace class and
$$`
 \tau_{X,Q}(p):=\operatorname{Tr}\bigl(\chi_{Y_Q}p(A_X)\chi_{Y_Q}\bigr)
 =\Bigl(\mathcal A_{g,n}-\frac n{Y_Q}\Bigr)\mathcal I(p)
  +n\,\mathcal P_{Y_Q}(p)+\mathcal O_X(p),
`
where $`\mathcal I(p)=\frac1{4\pi}\int_{\mathbb R}r\tanh(\pi r)p(f(r))\,dr`
and $`\mathcal P_Y(p)=2\int_0^{LQ}K_{H_p}(\varrho)\cosh(\varrho/2)
\mathsf H_{\lfloor2Y\sinh(\varrho/2)\rfloor}\,d\varrho`, with $`K_H` the Abel
transform $`K_H(\varrho)=-\frac1{\sqrt2\pi}\int_\varrho^\infty
\frac{H'(u)\,du}{\sqrt{\cosh u-\cosh\varrho}}` and
$`\mathsf H_m=\sum_{k=1}^mk^{-1}`.

-  If $`p\ge0` on the spectrum of $`A_X` then $`\tau_{X,Q}(p)\ge0`;
 in general $`|\tau_{X,Q}(p)|\le N_*(p)\tau_{X,Q}(x)`. More generally,
 if $`\psi=x\xi` with $`\xi` bounded and Borel on $`[0,a]`, then
 $`\chi_{Y_Q}\psi(A_X)\chi_{Y_Q}` is trace class and its trace, also
 after insertion of $`1-P_0` with $`P_0` as in (v), has absolute
 value at most $`\|\xi\|_{[0,a]}\tau_{X,Q}(x)` \[HuangGap, (5.29)\].

-  There are constants $`I_f,J_f,b_f` depending only on $`f` with
$$`
 |\mathcal I(p)|\le I_fN_{\mathbb R}(p),\qquad
 |\mathcal P_{Y_Q}(p)|\le J_fQ^2N_{\mathbb R}(p),\qquad
 |\mathcal P_{Y_Q}(x)|\le b_fQ .
`

-  There is a finite signed measure $`\mu_0` on $`[0,1]`, independent
 of $`n`, with $`\|\mu_0\|_{\mathrm{TV}}<5` and
 $`\omega_1(p)=p(a)+\int_{[0,1]}p\,d\mu_0`; in particular
 $`|\omega_1(x)|\le6a`.

-  Let $`P_0` be the orthogonal projection onto constants. The
 compressed trace
 $`\tau^\circ_{X,Q}(p):=\operatorname{Tr}\bigl(\chi_{Y_Q}p(A_X)(1-P_0)\chi_{Y_Q}\bigr)
 =\tau_{X,Q}(p)-\bigl(1-\frac n{\mathcal A_{g,n}Y_Q}\bigr)p(a)` is
 nonnegative when $`p\ge0` on $`[0,a]`, and
$$`
 \tau^\circ_{X,Q}(p)
 =\Bigl(\mathcal A_{g,n}-\frac n{Y_Q}\Bigr)\mathcal I(p)
  +n\,\mathcal P_{Y_Q}(p)+\mu_0(p)
  +\bigl(\mathcal O_X(p)-\omega_1(p)\bigr)
  +\frac{n\,p(a)}{\mathcal A_{g,n}Y_Q}.
`
The last term is the contribution of the mass of the constant
eigenfunction removed by the truncation.

*Parameters and scope.* Every complete finite-area no-orbifold X withn>=1;Q>=1,real polynomialp(0)=0,degree<=Q;A\_X positive <=a,YQ=3e^(LQ). General bounded-Borel psi=x xi also covered; no genus restriction.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The complete original polynomial, removed, signed measure, deterministic bounds and Borel trace use one physical cutoff and one original native spectral source. The Borel trace and its modulus bound are invariant under every Hilbert basis. The ordinary Bruin and coefficient hypotheses remain explicit.
:::

:::proof "v5:rev:lem-huang-trace"

Huang Theorem5.3,Props5.1/5.4,(5.44)–(5.45). Exact compressed kernel trace,positive spectral domination,identity/parabolic bounds,leading coefficient signed measure and exact removed constant mass. Do not assign a sign to the parabolic term.

:::

:::lemma_ "v5:rev:lem-huang-retained-mass" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.RetainedMassSource.source_retained_mass_all_cusps, WP.V5.Spectral.RetainedMassSource.ambient_normalized_eigenfunction_retained_tail, WP.V5.AmbientTransfer.enumerated_retained_mass") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "176", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-retained-mass", citation := "J.7 — Retained mass", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 484, endLine := 490 } }] }
%%%

*J.7 — Retained mass.*

If $`\psi` is a normalized $`L^2` eigenfunction of $`\Delta_X` with
eigenvalue $`0<\lambda\le1/4-\varepsilon`, including residual
eigenfunctions, then $`\|\chi_{Y_Q}\psi\|_2^2\ge1-e^{-2\sqrt\varepsilon LQ}`,
uniformly in the surface and in its number of cusps.

*Parameters and scope.* Every unit L2 eigenfunction with0<lambda<=1/4-epsilon,including residual;eachQ>=1;uniform inX,n,genus.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Original J.7 on the actual labeled cusp surface, including the residual zero Fourier mode and the no-cusp case. The C² proof retains the exact exponential factor and has only the three standard kernel axioms. Same-source ambient/WP atlas interfaces remain explicit and uninstantiated.
:::

:::proof "v5:rev:lem-huang-retained-mass"

Huang Lemma6.5: each cusp height tail bounded by exp(-2sqrt(epsilon)LQ) times its height3 mass; disjoint height3 regions sum to<=1.

:::

:::lemma_ "v5:rev:lem-huang-coefficients" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.original_huang_monomial_l1_bound, WP.V5.Spectral.CoefficientComposite.source_coefficients_J8, WP.V5.Spectral.CriticalCountProof.original_coefficient_norm_exists, WP.V5.Spectral.original_huang_coefficient_bounds_with_geometric_moments") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "176", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-coefficients", citation := "J.8 — Coefficient bounds", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 492, endLine := 506 } }] }
%%%

*J.8 — Coefficient bounds.*

(a) If $`p(x)=\sum_{t=1}^Qa_tx^t`, then
$`\sum_{t=1}^Q|a_t|\le7^QN_*(p)`.

(b) Let $`c_f\ge2` be the integer of
\[HuangGap, Proposition 3.6\] and $`D_0=2c_f+4`. There is $`C_0\ge2`,
depending only on $`f`, such that for all integers $`j\ge2`, $`Q,n\ge1` and
all real $`p=x\widetilde p` of degree at most $`Q`,
$$`
 |\omega_{j,n}(p)|\le\mathsf s^{j}[C_0(Q+j)]^{D_0j}N_*(p),
`
with no condition on the genus. With $`A_Q=(3C_0Q)^{D_0}` this gives
$`|\omega_{j,n}(p)|\le\mathsf s^jA_Q^jN_*(p)` for $`2\le j\le2Q`.

*Parameters and scope.* Every real p=x ptilde degree<=Q;monomial coefficient l1<=7^Q normptilde. Constants C0>=2,D0=2cf+4;all j>=2,Q,n>=1;no genus hypothesis.

*Formalization boundary.* For the native bordered geometry, one common integer governs the geometric moments and the exponent in both coefficient bounds. The monomial cost is $`7^Q`. The norm on the original carrier data follows by interpolation at odd cusp counts.
:::

:::proof "v5:rev:lem-huang-coefficients"

Huang Lemmas6.1/6.7; cusp polynomial interpolation at fixed auxiliary small cusp counts bounds canonical coefficients only; no actual finite-genus remainder is interpolated.

:::

:::lemma_ "v5:rev:lem-huang-first-moment" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.SharpFirstMoment.source_sharp_first_moment, WP.V5.Spectral.SharpFirstMoment.Paper.paper_first_moment, WP.V5.Spectral.SharpFirstMoment.Paper.target_iff") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "177", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-first-moment", citation := "J.9 — First moment of the truncated trace", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 508, endLine := 518 } }, { citation := "J.9 — First moment of the truncated trace", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 520, endLine := 530 } }] }
%%%

*J.9 — First moment of the truncated trace.*

Suppose $`1\le n\le g` and $`|\mathbb E_{g,n}\mathcal O_X(x)-\omega_1(x)|\le g`.
Then, for every $`Q\ge1`,
$$`
 \mathbb E_{g,n}\tau_{X,Q}(x)\le D_f(g+nQ),\qquad D_f=1+6a+6\pi I_f+b_f,
`
and every polynomial trace and orbital statistic of degree at most $`Q`
with zero constant term is absolutely integrable, with
$`\mathbb E_{g,n}|\mathcal O_X(p)|\le N_*(p)\{D_f(g+nQ)+(4\pi g+2\pi n)I_f+nJ_fQ^2\}`.

*Parameters and scope.* 1<=n<=g and explicit conditional |E O\_X(x)-omega1(x)|<=g;every Q>=1,D\_f=1+6a+6pi I\_f+b\_f;includes absolute integrability bound for all degree<=Q zero-constant polynomial statistics.

*Formalization boundary.* J.9 uses the same cutoff for every degree and every $`1\le n\le g`. The identity and parabolic estimates give the sharp first moment and the absolute trace integral. The source theorem chooses the common polynomial data before the subsequent quantifiers over the WP realizations.
:::

:::proof "v5:rev:lem-huang-first-moment" (uses := "v5:rev:lem-huang-trace")

Deterministic part of Huang Lemma6.8 proof, equations(6.5)–(6.6): insert p=x in exact trace identity,area<=6pi g,leading bound6a,parabolic base b\_f Q and orbital hypothesis; spectral domination gives all integrability. New critical/sublinear domains must establish the displayed orbital hypothesis separately.

:::

:::lemma_ "v5:rev:lem-huang-transfer" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ZeroCuspTransfer.source_polynomial_transfer_J10_of_classical_polynomiality, WP.V5.Spectral.ZeroCuspTransfer.original_cusp_polynomiality, WP.V5.Spectral.native_huang_cusp_polynomiality") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "177", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-transfer", citation := "J.10 — Polynomial transfer", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 532, endLine := 545 } }, { citation := "J.10 — Polynomial transfer", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 547, endLine := 562 } }] }
%%%

*J.10 — Polynomial transfer.*

Let $`Q\ge1`, $`q=Q+2`, and let $`p=x\widetilde p` be real of degree at most
$`Q`. Suppose that for every $`1\le t\le Q`
$$`
 \Bigl|g^{-1}\mathbb E_{g,n}\mathcal O_X(x^t)
  -\sum_{j=1}^{q-1}g^{-j}\omega_{j,n}(x^t)\Bigr|\le E ,
`
and that $`\mathsf sA_Q/g\le1/2`. Then
$$`
 \bigl|\mathbb E_{g,n}\mathcal O_X(p)-\omega_1(p)-g^{-1}\omega_{2,n}(p)\bigr|
 \le\Bigl\{\frac{2\mathsf s^3A_Q^3}{g^2}+7^QgE\Bigr\}N_*(p).
`

*Parameters and scope.* Q>=1,q=Q+2,p=x ptilde,degree<=Q;every1<=t<=Q satisfies displayed monomial error E; s A\_Q/g<=1/2.

*Formalization boundary.* The cusp polynomial is identified with the actual coefficients by uniqueness of the inverse-genus expansion. Its value at zero supplies the missing zero-cusp estimate.
:::

:::proof "v5:rev:lem-huang-transfer" (uses := "v5:rev:lem-huang-coefficients")

Deterministic part of Huang Prop6.9 proof: linearity and coefficient-l1 conversion cost7^Q gE; canonical higher coefficients form geometric series giving2s^3 A\_Q^3/g^2. Does not assert the new-domain monomial hypothesis.

:::

:::lemma_ "v5:rev:lem-huang-exceptional" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.critical_second_difference_weighted_positive, WP.V5.Spectral.NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum, WP.V5.Spectral.NormalSourceMean.original_weighted_distributions_J11_of_actual_spectrum, WP.V5.Spectral.NormalSourceMean.fixed_cusp_weighted_radon, WP.V5.Spectral.NormalSourceMean.fixed_cusp_positive_radon, WP.V5.Spectral.ActualDistribution.original_weighted_distributions_J11, WP.V5.Spectral.CriticalMeanProof.original_weighted_extension_exists, WP.V5.Spectral.CriticalMeanProof.original_exceptional_measure_exists") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "177", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-exceptional", citation := "J.11 — Weighted distributions and the exceptional measure", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 564, endLine := 588 } }] }
%%%

*J.11 — Weighted distributions and the exceptional measure.*

Put $`m=2D_0+2` (here $`m` is an order of differentiation, not the carrier complexity of Subsection (source rev:subsec-huang-inputs)). For each $`n\ge1` the functional
$`\mathscr K_n(q)=\omega_{2,n}(xq)` on polynomials $`q` extends uniquely
to a distribution on $`\mathbb R` supported in $`[0,a]` and of order at
most $`m`, with $`|\mathscr K_n(\varphi)|\le K_f(n+1)^2\|\varphi\|_{C^m([0,a])}`
for a constant $`K_f` depending only on $`f`. The unweighted extension
$`\mathscr V_n(\psi)=\mathscr K_n\bigl((\psi-\psi(0))/x\bigr)` restricts on
$`(1,\infty)` to a positive Radon measure $`\mu_n` supported in $`(1,a]`,
with $`\mu_n([b,a])\le C_{f,b}(n+1)^2` for $`1<b\le a`
\[HuangGap, (6.57)--(6.58)\]. The second difference in
$`n` of (source rev:eq-huang-quadratic-p) gives the weighted extension
$$`
 \mathscr T_2=\mathscr K_3-2\mathscr K_2+\mathscr K_1,\qquad
 \mathscr T_2(q)=W_2(xq),\qquad
 |\mathscr T_2(\varphi)|\le38K_f\|\varphi\|_{C^m([0,a])}.
`
There is a positive Radon measure $`\eta_2` on $`(1,a]` such that
$$`
 \mathscr T_2(\psi/x)=\int\psi\,d\eta_2,\qquad
 \eta_2([b,a])\le C_{f,b}\quad(1<b\le a),
`
for all $`\psi\in C_c^\infty((1,\infty))`; these tests may be nonzero at
$`a`, and the statement allows $`\eta_2` to have an atom at $`a`.

*Parameters and scope.* m=2D0+2;everyn>=1,weighted distributionK\_n supported\[0,a\],norm<=K\_f(n+1)^2;positive unweighted mu\_n and quadratic eta2 on(1,a\],tests can be nonzero at a; atom at a allowed at this stage.

*Formalization boundary.* Smooth polynomial approximation gives the weighted extension. At each fixed odd cusp count take the genus limit of the actual positive trace. Positivity of the leading cusp coefficient yields the Radon representation on the open interval above one. The argument retains possible mass at the upper endpoint.
:::

:::proof "v5:rev:lem-huang-exceptional"

Huang Lemma6.10/Thm6.11 plus exact second cusp difference. K3-2K2+K1 gives T2 and bound38K\_f; positivity/measure extension is classical input,absence of endpoint atom is the paper identification result.

:::

:::lemma_ "v5:rev:lem-huang-detector" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ActualTraceReview.original_binomial_detector_J12_of_native_bruin, WP.V5.Spectral.NormalSourceMean.actual_detector_response_of_fixed_cusp_trace, WP.V5.Spectral.ActualTraceReview.actual_j27_count_of_native_bruin_coefficients, WP.V5.AmbientSpectral.NativeBruinPolynomialTraceData.full_diagonal, WP.V5.AmbientSpectral.continuous_orbitAbelKernel, WP.V5.Spectral.ActualTraceReview.actual_j12_detector_scalar_family, WP.V5.Spectral.ActualTraceReview.actual_j27_count_from_full_diagonal, WP.V5.Spectral.ActualTraceReview.actual_detector_below_transition_jets, WP.V5.Spectral.ActualResponse.actual_degree_independent_detector_response, WP.V5.Spectral.DetectorProof.actual_detector_primitives") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "177", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-huang-detector", citation := "J.12 — Detector and count bound", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 590, endLine := 616 } }] }
%%%

*J.12 — Detector and count bound.*

Fix $`0<\varepsilon<1/4` and put $`b_\varepsilon=f(i\sqrt\varepsilon)\in(1,a)`.
There are $`\kappa_\varepsilon>0`, $`B_\varepsilon<\infty`, an integer
$`Q_\varepsilon` and, for every $`Q\ge1`, a real polynomial $`p_Q` of degree
$`Q` with $`p_Q(0)=0`, $`p_Q(a)=1` and $`0\le p_Q\le1` on $`[0,a]`, such that
for $`Q\ge Q_\varepsilon`
$$`
 N_*(p_Q)\le B_\varepsilon,\qquad
 N_{\mathbb R}(p_Q)\le B_\varepsilon e^{-\kappa_\varepsilon Q},\qquad
 \inf_{[b_\varepsilon,a]}p_Q\ge1-e^{-8\kappa_\varepsilon Q}.
`
Let $`N_\varepsilon(X)` be the number of eigenvalues of $`\Delta_X` in
$`(0,1/4-\varepsilon]`, counted with multiplicity and including residual
eigenvalues. Moreover $`e^{-8\kappa_\varepsilon Q}\le\tfrac12` and
$`e^{-2\sqrt\varepsilon LQ}\le\tfrac12` for $`Q\ge Q_\varepsilon`
\[HuangGap, (6.14)\]. Then, by (source rev:eq-huang-detector) and
Lemma (source rev:lem-huang-retained-mass),
$$`
 N_\varepsilon(X)\le4\,\tau^\circ_{X,Q}(p_Q)\qquad(Q\ge Q_\varepsilon).
`
Finally, there is $`C_{f,\varepsilon}` such that, for all $`n\ge1` and
$`Q\ge Q_\varepsilon`, without any genus condition,
$$`
 |\omega_{2,n}(p_Q)|\le C_{f,\varepsilon}(n+1)^2 .
`

*Parameters and scope.* Each fixed epsilon in(0,1/4),every Q>=1 has degree Q detector withp(0)=0,p(a)=1,0<=p<=1;exponential bounds forQ>=Qepsilon;count includes all positive subthreshold multiplicities. Degree-independent coefficient bound has no genus condition.

*Formalization boundary.* A fixed bump supplies the polynomial window and response estimate. The actual pointwise binomial count controls the same trace with the stated WP data.
:::

:::proof "v5:rev:lem-huang-detector" (uses := "v5:rev:lem-huang-exceptional, v5:rev:lem-huang-retained-mass, v5:rev:lem-huang-trace")

Huang Lemma6.4,(6.26),Prop6.12; combine retained mass and detector lower value to get N<=4tau^circ; split polynomial below transition to apply exceptional mass bound for degree-independent coefficient.

:::

:::theorem "v5:ext:chebyshev-smooth-approximation" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.compactDerivativeNorm, WP.V5.Task2.CriticalMoving.shiftedChebyshevCoefficient, WP.V5.Task2.CriticalMoving.shiftedChebyshevTruncation, WP.V5.Task2.CriticalMoving.smooth_chebyshev_approximation")
%%%
source := { document := "paper-v5", spans := #[{ page := "182", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Smooth Chebyshev approximation with derivative control", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 58, endLine := 67 } }] }
%%%

*Unnumbered — Smooth Chebyshev approximation with derivative control.*

For a smooth function on a compact interval, shifted Chebyshev partial sums converge in every fixed derivative norm. Quantitatively the degree-Q truncation error in C^m is bounded by a fixed constant times Q^-K times a sufficiently high C^(K+2m+2) norm, for each fixed K,m.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial proof depended on unproved inputs. The three original scalar definitions retain their exact names, values and original types in the unique Mathlib-only definition owner. The public smooth approximation is an exact wrapper to one independently sourced ordinary finite-order Chebyshev composition. Its coefficient-decay/reconstruction/termwise-derivative/endpoint and tail steps remain explicitly deferred classical mathematics. The actual source psi\_c family and its derivative/subpower estimates are separate own obligations.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Target gives its own coefficient integration-by-parts derivation appQ58–67, and uses fixed-test version14e88–100. This primitive can be proved locally; no unsupported literature axiom is inferred. — Exact independent locator/complete applicability still pending; source usage is verified
:::

:::proof "v5:ext:chebyshev-smooth-approximation"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::lemma_ "v5:rev:input-exact" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.AmbientSpectral.actual_huang_borel_traces_basis_independent, WP.V5.AmbientSpectral.actual_original_compressed_polynomial_trace, WP.V5.AmbientSpectral.actual_original_removed_trace_with_leading_measure, WP.V5.Spectral.LeadingMeasure.original_leading_mu₀_variation_lt_five, WP.V5.Spectral.LeadingMeasure.original_huang_leading_mu₀_identity") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "182", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:input-exact", citation := "Unnumbered — Original positive compressed trace and constant cancellation", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 92, endLine := 110 } }] }
%%%

*Unnumbered — Original positive compressed trace and constant cancellation.*

(\[HuangGap, Theorem 5.3, Proposition 5.1 and equations (5.44)--(5.45)\].)
For every such $`X`, $`Q` and $`p`, the compression $`\chi_Qp(A_X)\chi_Q`
is trace class and
$$`
 \operatorname{Tr}\bigl(\chi_Qp(A_X)(I-P_0)\chi_Q\bigr)
 =\Bigl(\operatorname{area}(X)-\frac n{Y_Q}\Bigr)\mathcal I(p)
  +n\mathcal P_{Y_Q}(p)+\mu_0(p)+\frac{n\,p(a_0)}{\operatorname{area}(X)Y_Q}
  +\bigl(\mathcal O_X(p)-\omega_1(p)\bigr),
`
where $`\mu_0` is a fixed signed measure supported in $`[0,1]` with
total variation less than $`5`, and $`\omega_1(p)=p(a_0)+\mu_0(p)` is
independent of $`n`. Moreover $`\tau_{X,Q}(p)\ge0` when $`p\ge0` on the
spectrum of $`A_X`, and $`|\tau_{X,Q}(p)|\le N_*(p)\tau_{X,Q}(x)`.
More generally, if $`\psi=x\xi` with $`\xi` bounded and Borel on
$`[0,a_0]`, then $`\chi_Q\psi(A_X)(I-P_0)\chi_Q` is trace class and
$`|\operatorname{Tr}(\chi_Q\psi(A_X)(I-P_0)\chi_Q)|
\le\|\xi\|_{[0,a_0]}\tau_{X,Q}(x)`
\[HuangGap, (5.29) and (6.63)\].

*Parameters and scope.* Fix one admissible multiplier $`h=b_0*b_0` with $`\operatorname{supp}h\subset[-L,L]`, $`L>0`, $`f=\widehat h` and $`a_0=f(i/2)` (the same endpoint denoted $`a` in Appendix J). Here $`X` is a complete connected finite-area hyperbolic surface of genus $`g` with $`n\ge1` cusps and no orbifold points. For an integer $`Q\ge1`, set $`Y_Q=3e^{LQ}`; $`\chi_Q` is multiplication by the indicator of the complement of its width-one cusp tails above $`Y_Q`, $`P_0` is the orthogonal projection onto constants, and $`A_X` is the actual Laplace spectral multiplier $`f(r(\lambda))`. The test is a real polynomial $`p(x)=x\widetilde p(x)` with $`p(0)=0` and $`\deg p\le Q`. Write $`N_*(p)=\|\widetilde p\|_{[0,a_0]}` and $`N_{\mathbb R}(p)=\|\widetilde p\|_{[0,1]}`. The symbols $`\tau_{X,Q}`, $`\mathcal I` and $`\mathcal P_{Y_Q}` use the compressed-trace notation. The orbital term $`\mathcal O_X(p)` and leading functional $`\omega_1(p)` are those of the canonical orbital definitions. In the Borel extension, $`\psi(x)=x\xi(x)` with $`\xi` bounded and Borel on $`[0,a_0]`. Universal in every such actual surface $`X`, integer $`Q\ge1`, polynomial $`p` and bounded Borel quotient $`\xi`. No relation between genus, cusp count and degree is imposed. The finite signed measure $`\mu_0` is supplied by the classical result and depends only on the fixed multiplier; it is not an additional freely chosen hypothesis.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. Original (I1) on the same physical cutoff, including the exact signed constant-removed formula, the fixed signed measure of variation less than five, original positivity and polynomial quotient bound, and the bounded Borel trace-class inequality in every Hilbert basis. Ordinary native Bruin and coefficient hypotheses remain explicit.

Background links: {bpref "v5:rev:lem-huang-trace"}[v5:rev:lem-huang-trace].
:::

:::proof "v5:rev:input-exact"

Restated from Huang v1 under its displayed original hypotheses. No critical or sublinear extension is contained in this node.

:::

:::lemma_ "v5:rev:input-deterministic" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ActualTraceDeterministic.original_deterministic_trace_input") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace")
%%%
source := { document := "paper-v5", spans := #[{ page := "182", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:input-deterministic", citation := "Unnumbered — Original deterministic real-spectrum trace bounds", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 111, endLine := 117 } }] }
%%%

*Unnumbered — Original deterministic real-spectrum trace bounds.*

(\[HuangGap, Proposition 5.4\].)
There are constants $`I_f,J_f`, depending only on $`f`, such that for
every integer $`Q\ge1` and every such $`p`,
$`|\mathcal I(p)|\le I_fN_{\mathbb R}(p)` and
$`|\mathcal P_{Y_Q}(p)|\le J_fQ^2N_{\mathbb R}(p)`. These bounds use
only the values of $`\widetilde p` on the real spectral image $`[0,1]`.

*Parameters and scope.* Fix one admissible multiplier $`h=b_0*b_0` with $`\operatorname{supp}h\subset[-L,L]`, $`L>0`, $`f=\widehat h` and $`a_0=f(i/2)` (the same endpoint denoted $`a` in Appendix J). The test is a real polynomial $`p(x)=x\widetilde p(x)` with $`p(0)=0` and $`\deg p\le Q`. Write $`N_*(p)=\|\widetilde p\|_{[0,a_0]}` and $`N_{\mathbb R}(p)=\|\widetilde p\|_{[0,1]}`. The symbols $`\tau_{X,Q}`, $`\mathcal I` and $`\mathcal P_{Y_Q}` use the compressed-trace notation. For every integer $`Q\ge1` and every real zero-constant polynomial of degree at most $`Q`. The finite constants $`I_f,J_f` depend only on the fixed multiplier (and hence its fixed support parameter $`L`), never on $`X,g,n,Q` or $`p`. This deterministic input has no genus or cusp-count threshold.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Original (I2) on the real spectral image. One support scale and the two constants depend only on the fixed bump. The convergence and bounds for the actual identity and parabolic integrals are uniform in the polynomial variables and every degree cutoff, with no genus or cusp restriction.

Background links: {bpref "v5:rev:lem-huang-trace"}[v5:rev:lem-huang-trace].
:::

:::proof "v5:rev:input-deterministic"

Restated from Huang v1 under its displayed original hypotheses. No critical or sublinear extension is contained in this node.

:::

:::lemma_ "v5:rev:input-first-moment" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.original_moving_additive_of_actual_source, WP.V5.Spectral.NormalSourceMean.original_moving_additive_first_moment") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "182", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:input-first-moment", citation := "Unnumbered — Original additive-threshold first moment", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 118, endLine := 124 } }] }
%%%

*Unnumbered — Original additive-threshold first moment.*

(\[HuangGap, Lemma 6.8, equation (6.43)\].)
There is an integer $`c_3\ge2`, depending only on $`f`, such that
$`\mathbb E\tau_{X,Q}(x)\le D_f(g+nQ)` for every $`Q\ge1` whenever
$`g\ge c_3\mathsf s^2+[2c_3]^{c_3}\mathsf s`; here $`D_f` depends only on $`f`.
At this threshold every degree-at-most-$`Q` polynomial trace is
absolutely integrable.

*Parameters and scope.* Fix one admissible multiplier $`h=b_0*b_0` with $`\operatorname{supp}h\subset[-L,L]`, $`L>0`, $`f=\widehat h` and $`a_0=f(i/2)` (the same endpoint denoted $`a` in Appendix J). Here $`X` is a complete connected finite-area hyperbolic surface of genus $`g` with $`n\ge1` cusps and no orbifold points. For an integer $`Q\ge1`, set $`Y_Q=3e^{LQ}`; $`\chi_Q` is multiplication by the indicator of the complement of its width-one cusp tails above $`Y_Q`, $`P_0` is the orthogonal projection onto constants, and $`A_X` is the actual Laplace spectral multiplier $`f(r(\lambda))`. For expectations, $`X` has the actual normalized Weil–Petersson law on $`\mathcal M_{g,n}`; put $`\mathsf s=n+1`. The coefficients $`\omega_1,\omega_{2,n}` are the fixed canonical orbital coefficients for this multiplier. There is an integer $`c_3\ge2`, depending only on $`f`, such that the assertion holds simultaneously for every integer $`Q\ge1` whenever $`g\ge c_3\mathsf s^2+[2c_3]^{c_3}\mathsf s`. The constant $`D_f` depends only on the fixed multiplier. The polynomial-integrability assertion ranges over all real polynomials with zero constant term and degree at most $`Q`. This is Huang’s original additive threshold.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The real first moment is evaluated at the original additive threshold with the original test and exact scale, using the same moving positive spectrum and one coefficient constant. The old polynomial and orbital source roots remain as ordinary external inputs.

Background links: {bpref "v5:rev:lem-huang-first-moment"}[v5:rev:lem-huang-first-moment].
:::

:::proof "v5:rev:input-first-moment"

Restated from Huang v1 under its displayed original hypotheses. No critical or sublinear extension is contained in this node.

:::

:::lemma_ "v5:rev:input-orbital" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.original_moving_additive_of_actual_source, WP.V5.Spectral.NormalSourceMean.original_moving_additive_orbital") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:def:wp-random-surface, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "183", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:input-orbital", citation := "Unnumbered — Original additive-threshold polynomial orbital estimate", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 125, endLine := 135 } }] }
%%%

*Unnumbered — Original additive-threshold polynomial orbital estimate.*

(\[HuangGap, Proposition 6.9, equations (6.46)--(6.47)\].)
With $`D_0,C_0` from \[HuangGap, Lemma 6.7\], $`D_3=\max\{D_0,3c_3\}`
and $`A_Q=(3C_0Q)^{D_0}`, there is $`C_{\rm add}\ge2`, depending only on
$`f`, such that for all integers $`n,Q\ge1` with
$`g\ge C_{\rm add}\mathsf s^2+C_{\rm add}Q^{D_3}\mathsf s` and every such $`p`,
$$`
 \bigl|\mathbb E\mathcal O_X(p)-\omega_1(p)-g^{-1}\omega_{2,n}(p)\bigr|
 \le\Bigl\{\frac{2\mathsf s^3A_Q^3}{g^2}+\frac{\mathsf s^2}{g}2^{-Q}\Bigr\}N_*(p).
`
This threshold implies the one in (source rev:input-first-moment).

*Parameters and scope.* Fix one admissible multiplier $`h=b_0*b_0` with $`\operatorname{supp}h\subset[-L,L]`, $`L>0`, $`f=\widehat h` and $`a_0=f(i/2)` (the same endpoint denoted $`a` in Appendix J). The test is a real polynomial $`p(x)=x\widetilde p(x)` with $`p(0)=0` and $`\deg p\le Q`. Write $`N_*(p)=\|\widetilde p\|_{[0,a_0]}` and $`N_{\mathbb R}(p)=\|\widetilde p\|_{[0,1]}`. The symbols $`\tau_{X,Q}`, $`\mathcal I` and $`\mathcal P_{Y_Q}` use the compressed-trace notation. For expectations, $`X` has the actual normalized Weil–Petersson law on $`\mathcal M_{g,n}`; put $`\mathsf s=n+1`. The coefficients $`\omega_1,\omega_{2,n}` are the fixed canonical orbital coefficients for this multiplier. Use the constants $`D_0,C_0` from Huang’s canonical coefficient bound and $`c_3` from his original first-moment input. Put $`D_3=\max\{D_0,3c_3\}` and $`A_Q=(3C_0Q)^{D_0}`. There is $`C_{\rm add}\ge2`, depending only on $`f`, such that the estimate holds for every pair of integers $`n,Q\ge1` and every indicated polynomial whenever $`g\ge C_{\rm add}\mathsf s^2+C_{\rm add}Q^{D_3}\mathsf s`. The constants are independent of $`g,n,Q,p`. The two original threshold summands are retained separately.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The actual normalized trace is split into its complete finite coefficient expansion and has the original two-term error at the same moving threshold. The old polynomial and orbital source roots remain as ordinary external inputs.
:::

:::proof "v5:rev:input-orbital"

Restated from Huang v1 under its displayed original hypotheses. No critical or sublinear extension is contained in this node.

:::

:::lemma_ "v5:rev:input-distribution" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ActualDistribution.original_moving_weighted_distribution_inputs") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "183", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:input-distribution", citation := "Unnumbered — Original finite-order weighted exceptional distributions", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 136, endLine := 153 } }] }
%%%

*Unnumbered — Original finite-order weighted exceptional distributions.*

(\[HuangGap, Lemma 6.10 and Theorem 6.11\], with the quadratic identity \[HuangGap, (3.56)\].)
Put $`m=2D_0+2`. For each $`n\ge1` the functional
$`\mathscr K_n(q)=\omega_{2,n}(xq)` on polynomials extends uniquely to a
distribution supported in $`[0,a_0]` of order at most $`m`, with
$`|\mathscr K_n(\varphi)|\le K_f(n+1)^2\|\varphi\|_{C^m([0,a_0])}` for a
constant $`K_f` depending only on $`f`. The exact identity
$`\omega_{2,n}=W_0+nW_1+\binom n2W_2` gives
$`\mathscr K_n=\mathscr K^{(0)}+n\mathscr K^{(1)}+\binom n2\mathscr T_2`,
where $`\mathscr T_2=\mathscr K_3-2\mathscr K_2+\mathscr K_1`,
$`\mathscr K^{(1)}=3\mathscr K_2-\mathscr K_3-2\mathscr K_1` and
$`\mathscr K^{(0)}=3\mathscr K_1-3\mathscr K_2+\mathscr K_3` are the
weighted extensions of $`W_2`, $`W_1` and $`W_0`; each has order at most
$`m` and norm at most $`C_f` on $`C^m([0,a_0])`. On $`(1,a_0]` the
distribution $`\mathscr T_2` is the positive measure $`x\eta_2` of
(source eq:critical-weighted-distribution), and
$`\mathscr T_2(\psi/x)=\int\psi\,d\eta_2` for smooth $`\psi` vanishing
near $`[0,1]`, including tests with $`\psi(a_0)\ne0`.

*Parameters and scope.* Fix one admissible multiplier $`h=b_0*b_0` with $`\operatorname{supp}h\subset[-L,L]`, $`L>0`, $`f=\widehat h` and $`a_0=f(i/2)` (the same endpoint denoted $`a` in Appendix J). Here $`n\ge1` is an integer and $`q` is a polynomial; $`\mathscr K_n(q)=\omega_{2,n}(xq)` uses the same canonical coefficients and quadratic functionals $`W_0,W_1,W_2`. Put $`m=2D_0+2`. The symbol $`\varphi` denotes a smooth test near $`[0,a_0]`; in the exceptional-measure identity, $`\psi` is smooth and vanishes near $`[0,1]`, while $`\psi(a_0)` may be nonzero. For every integer $`n\ge1`, with no actual-genus or polynomial-degree condition. The order $`m` is fixed by the multiplier; $`K_f,C_f` depend only on that choice and not on $`n`. The distributions $`\mathscr K_n,\mathscr K^{(0)},\mathscr K^{(1)},\mathscr T_2` and measure $`\eta_2` are the unique weighted extensions and exceptional measure in the result, not extra input fields. No assertion that $`\eta_2` lacks an atom at $`a_0` is assumed.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The actual moving positive spectral distribution has one finite-order realization, its positive Radon restriction, both heat-derived combinations and the quadratic endpoint combination. The three displayed integral laws and their common uniform bound hold on the same shifted spectrum with the original eta scale and all values of the threshold atom. The ten older ordinary analytic inputs and the source geometry remain explicit.

Background links: {bpref "v5:rev:lem-huang-exceptional"}[v5:rev:lem-huang-exceptional].
:::

:::proof "v5:rev:input-distribution"

Restated from Huang v1 under its displayed original hypotheses. No critical or sublinear extension is contained in this node.

:::

:::lemma_ "v5:rev:input-retained" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.RetainedMassSource.source_retained_mass_all_cusps, WP.V5.AmbientTransfer.enumerated_retained_mass") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace")
%%%
source := { document := "paper-v5", spans := #[{ page := "183", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:input-retained", citation := "Unnumbered — Original retained-mass input", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 154, endLine := 159 } }] }
%%%

*Unnumbered — Original retained-mass input.*

(\[HuangGap, Lemma 6.5\].)
If $`u` is a normalized eigenfunction with eigenvalue
$`0<\lambda\le1/4-\varepsilon`, then
$`\|\chi_Qu\|_2^2\ge1-e^{-2\sqrt\varepsilon LQ}`, uniformly in the
surface and in its cusp count.

*Parameters and scope.* Fix one admissible multiplier $`h=b_0*b_0` with $`\operatorname{supp}h\subset[-L,L]`, $`L>0`, $`f=\widehat h` and $`a_0=f(i/2)` (the same endpoint denoted $`a` in Appendix J). Here $`X` is a complete connected finite-area hyperbolic surface of genus $`g` with $`n\ge1` cusps and no orbifold points. For an integer $`Q\ge1`, set $`Y_Q=3e^{LQ}`; $`\chi_Q` is multiplication by the indicator of the complement of its width-one cusp tails above $`Y_Q`, $`P_0` is the orthogonal projection onto constants, and $`A_X` is the actual Laplace spectral multiplier $`f(r(\lambda))`. Let $`0<\varepsilon<1/4` and let $`u\in L^2(X)` be a normalized Laplace eigenfunction with $`0<\lambda\le1/4-\varepsilon`; residual eigenfunctions are included. For every actual surface, every $`\varepsilon\in(0,1/4)`, every eigenfunction and every integer $`Q\ge1` satisfying the indicated conditions. The estimate is uniform in the surface, genus and number of cusps; no genus/cusp growth or degree threshold is required. The only fixed multiplier parameter in its error is $`L`.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Original (I6) with the exact factor-one uniform error for all original normalized eigenfunctions in the stated gap, including residual modes. Same-surface ordinary spectral/cusp-atlas data remain explicit.

Background links: {bpref "v5:rev:lem-huang-retained-mass"}[v5:rev:lem-huang-retained-mass].
:::

:::proof "v5:rev:input-retained"

Restated from Huang v1 under its displayed original hypotheses. No critical or sublinear extension is contained in this node.

:::

:::lemma_ "v5:ext:huang-boundary-intersections" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "185", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Order-zero normalized intersection error and end ratio", text := some { path := "source/arxiv-v5/appQ-moving-edge.tex", startLine := 360, endLine := 383 } }] }
%%%

*Unnumbered — Order-zero normalized intersection error and end ratio.*

For the normalized intersection bracket of Huang Proposition2.3, uniformly at its linear-in-p genus threshold, absolute difference from1 is at most C(p+1)g^-1 E2(total degree),with E2(v)=1+v+v^2/2. Past the dimension cutoff the bracket is0; total degree>=g preserves this inequality. Also V\_g,j/V\_g,j+1=(8pi^2g)^-1(1+O((j+1)/g)).

*Parameters and scope.* Uniform normalized bracket convention must equal the WP volumes used in the boundary series; p<=sqrt(g) and fixed number of positive lengths suffice here.

*Formalization boundary.* Task2 BLOCKED: Actual WP boundary volumes jointly identified with the same carrier/cusp allocation and canonical generating functions. Existing PsiTheory/WeilPeterssonGeometry are explicit interfaces, not supplied actual moduli realizations.
:::

:::proof "v5:ext:huang-boundary-intersections"

Huang v1 Proposition2.3,with order-zero estimates originating in Hide–Macera–Thomas Theorem4.2. The growing-length boundary summation is the new eq:edge-boundary-volume node.

:::

:::theorem "v5:ext:cheng-yau-gradient" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "189", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Cheng–Yau local logarithmic gradient estimate", text := some { path := "source/arxiv-v5/appQa-edge-type-moments.tex", startLine := 59, endLine := 74 } }] }
%%%

*Unnumbered — Cheng–Yau local logarithmic gradient estimate.*

A positive harmonic function on a fixed-radius ball in a complete Riemannian manifold with a fixed Ricci lower bound has a uniform interior bound for the norm of its logarithmic gradient. Applied on the universal cover H2 times R to exp(sqrt(beta)t)u for0<beta<1/4, this gives a uniform logarithmic gradient bound for the positive model eigenfunction, independent of quotient injectivity radius.

*Formalization boundary.* Task2 BLOCKED: A common complete Riemannian manifold/harmonic function/Ricci lower-bound representation with the exact Cheng–Yau ball/radius hypotheses is not supplied. The actual H2×R application and quotient observation are separate.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [Cheng–Yau, Differential equations on Riemannian manifolds and their geometric applications, CPAM28(1975),333–354, DOI10.1002/cpa.3160280303. Target does not give an exact theorem number; original theorem locator remains to verify before external admission. — Exact independent locator/complete applicability still pending; source usage is verified](https://doi.org/10.1002/cpa.3160280303)
:::

:::proof "v5:ext:cheng-yau-gradient"

Independent input; the separate paper application must verify all its hypotheses.

:::

:::proposition "v5:ext:hewu-relative-cheeger-compact" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "195", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Compact relative Neumann Cheeger inequality", text := some { path := "source/arxiv-v5/appJ-supercritical-comparison.tex", startLine := 45, endLine := 56 } }] }
%%%

*Compact relative Neumann Cheeger inequality.*

For a compact connected hyperbolic surface with geodesic boundary, the first positive Neumann eigenvalue is at least h\_N^2/4, where h\_N counts only interior perimeter and divides by the smaller complementary area. The cusped extension is a separate density/coarea proof in this paper.

*Parameters and scope.* For a compact connected hyperbolic surface with geodesic boundary, the first positive Neumann eigenvalue is at least h\_N^2/4, where h\_N counts only interior perimeter and divides by the smaller complementary area. The cusped extension is a separate density/coarea proof in this paper. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

*Literature.* [He and Wu, arXiv:2207.12919v2, relative Cheeger definition and Theorem 9, PDF p.10. — precise source statement inspected](https://arxiv.org/pdf/2207.12919v2)
:::

:::proof "v5:ext:hewu-relative-cheeger-compact"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:hewu-elementary-isoperimetry" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Local.ConformalWitness.AnchoredHull.actual_disk_or_annulus_area_le_full_perimeter")
%%%
source := { document := "paper-v5", spans := #[{ page := "195", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Hyperbolic disk/cylinder isoperimetry", text := some { path := "source/arxiv-v5/appJ-supercritical-comparison.tex", startLine := 63, endLine := 71 } }] }
%%%

*Hyperbolic disk/cylinder isoperimetry.*

For a domain with piecewise smooth boundary in a hyperbolic surface, if it is topologically a disk or cylinder, its area is at most the full boundary length. The paper charges the shorter boundary-parallel arc to obtain its additional factor two.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The original open hyperbolic disk or annulus on the same quotient has area at most its full one-dimensional boundary measure, with the original local border hypotheses. The registered compact-test Gauss–Green estimate is the sole transitive admission. M.1 remains deferred.

*Literature.* [He and Wu, arXiv:2207.12919v2, Lemma 10 and proof of Lemma 12, PDF p.11; Lemma 10 points to Buser Section 8.1. — precise source statement inspected](https://arxiv.org/pdf/2207.12919v2)
:::

:::proof "v5:ext:hewu-elementary-isoperimetry"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:farb-margalit-isotopy" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "196", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Simultaneous curve isotopy and ambient extension", text := some { path := "source/arxiv-v5/appJ-supercritical-comparison.tex", startLine := 120, endLine := 139 } }] }
%%%

*Simultaneous curve isotopy and ambient extension.*

Needed finite-family specialization: disjoint essential homotopic simple curves can be placed in minimal position and simultaneously isotoped to ordered disjoint near-geodesic representatives; peripheral and contractible families may be pushed into collars/disks; the finite ambient isotopy fixes the original boundary and has compact support. Keep the signed-area transport argument as new paper work.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Task1 still marks this exact classical source/applicability pending; no external theorem admission is authorized merely because a theorem name sounds classical. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [Farb-Margalit, A Primer on Mapping Class Groups (2012), Corollary 1.9 and Propositions 1.10-1.11 as cited in the paper. Exact boundary/compact-support adaptation has not been checked against the book. — exact applicability or locator pending](https://press.princeton.edu/books/paperback/9780691147949/a-primer-on-mapping-class-groups)
:::

:::proof "v5:ext:farb-margalit-isotopy"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:lib:rayleigh-finite-spectrum" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "ContinuousLinearMap.rayleighQuotient, IsSelfAdjoint.hasEigenvector_of_isMinOn, LinearMap.IsSymmetric.hasEigenvector_eigenvectorBasis, LinearMap.IsSymmetric.eigenvalues_antitone")
%%%
source := { document := "paper-v5", spans := #[{ page := "196", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Rayleigh quotient and finite-dimensional symmetric spectrum", text := some { path := "source/arxiv-v5/appJ-supercritical-comparison.tex", startLine := 151, endLine := 158 } }] }
%%%

*Rayleigh quotient and finite-dimensional symmetric spectrum.*

Mathlib defines the Rayleigh quotient of a bounded linear map and proves finite-dimensional symmetric spectral decomposition and extremal-eigenvector results. These components do not establish min-max for the unbounded Laplacian form on a cusped surface.

*Parameters and scope.* Connected finite-area hyperbolic surfaces with geodesic boundary and possible cusps; h\_N uses interior perimeter only; H\_int ranges over nonperipheral internal multicurves with both complementary sides connected, with empty infimum ∞. In tree comparisons γ∈(0,1\], δ<b small, piece means and collar averages are of real H¹ functions. The deterministic constants C and small circumference threshold are absolute, independent of topological signature; retain all displayed positivity assumptions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Only bounded self-adjoint and finite-dimensional symmetric inner-product operators under the exact printed typeclass hypotheses. Not the actual unbounded surface Laplacian.

Library survey only: finite-dimensional bounded-operator facts are not identified with the actual unbounded cusped-surface min-max theorem.
:::

:::proof "v5:lib:rayleigh-finite-spectrum"

Read the actual Mathlib modules; no claim of an exact PDE theorem match.

:::

:::proposition "v5:ext:htsphere-volume" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.DenseGeometry.htsphere_volume, WP.V5.DenseGeometry.htsphere_volume_proved, WP.V5.DenseGeometry.htsphere_volume_two_sided, WP.V5.DenseGeometry.htsphere_volume_two_sided_proved")
%%%
source := { document := "paper-v5", spans := #[{ page := "199", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Genus-zero WP volume asymptotic", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 78, endLine := 91 } }] }
%%%

*Genus-zero WP volume asymptotic.*

For N->infinity, V\_\{0,N\}=P^(N-3) N! (N+1)^(-7/2) x\_c^(-N) (B\_0+O(1/N)), with P=2pi^2, B\_0>0 and x\_c=-j\_0 J\_0\\prime(j\_0)/2, j\_0 the first positive zero of J\_0. Together with positivity of stable small volumes this gives two-sided bounds for every stable N>=3.

*Parameters and scope.* For N->infinity, V\_\{0,N\}=P^(N-3) N! (N+1)^(-7/2) x\_c^(-N) (B\_0+O(1/N)), with P=2pi^2, B\_0>0 and x\_c=-j\_0 J\_0\\prime(j\_0)/2, j\_0 the first positive zero of J\_0. Together with positivity of stable small volumes this gives two-sided bounds for every stable N>=3. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The exact sphere coefficient and volume estimate has the stated leading scale and relative O(1/N) rate, and both bounds at every stable finite size. Its earlier ordinary analytic inputs remain.

*Literature.* [Hide and Thomas, arXiv:2209.15568v3, Theorem 2.2 (Manin-Zograf Theorem 6.1), PDF p.6. Theorem 2.1 there is integration, not a second volume estimate. — precise source statement inspected](https://arxiv.org/pdf/2209.15568v3)
:::

:::proof "v5:ext:htsphere-volume"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:cgt-injectivity" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Spectral.UniformInjectivity.actual_uniform_global_injectivity")
%%%
source := { document := "paper-v5", spans := #[{ page := "199", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Curvature and noncollapse imply injectivity bound", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 128, endLine := 138 } }] }
%%%

*Curvature and noncollapse imply injectivity bound.*

Needed specialization: a complete smooth surface with uniform two-sided sectional curvature bounds and a uniform positive lower bound for volumes of fixed small balls has a uniform positive injectivity radius. The local new metric balls and noncollapse must be proved for the actual modified metric.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* The original register records the listed statements. Their source and applicability are still under review. The initial proof depended on unproved inputs. The compact specialization used in the paper is checked on the actual filled metrics and all actual points. One radius is chosen before all source groups, genera and cusp labels. The regional geometric estimates and source noncollapse are proved. The exact registered compact CGT comparison and the smooth metric dictionary remain ordinary dependencies. This checks the application used in Appendix K.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* [Cheeger-Gromov-Taylor, JDG 17 (1982), Theorem 4.7(i), formula (4.23), cited by the paper; DOI retrieval failed in this pass, so the exact radius and normalization hypotheses remain to be checked. — exact applicability or locator pending](https://doi.org/10.4310/jdg/1214436699)
:::

:::proof "v5:ext:cgt-injectivity"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:nps-distributional-conformal" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "200", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Distributional conformal classification with slow genus growth", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 196, endLine := 203 } }] }
%%%

*Distributional conformal classification with slow genus growth.*

For closed Riemannian surfaces M\_i with |sectional curvature|<=1, inj(M\_i)>epsilon>0, and (genus(M\_i)+1)/area(M\_i)->0, every distributional limit under uniform area roots is supported on surfaces conformal to C or C\*. For our uniformly bounded curvature a fixed rescaling is required.

*Parameters and scope.* For closed Riemannian surfaces M\_i with |sectional curvature|<=1, inj(M\_i)>epsilon>0, and (genus(M\_i)+1)/area(M\_i)->0, every distributional limit under uniform area roots is supported on surfaces conformal to C or C\*. For our uniformly bounded curvature a fixed rescaling is required. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

*Literature.* [Namazi, Pankka and Souto, arXiv:1208.2130v2, Theorem 1.4, PDF p.3. The extension from deterministic sequences to random mixtures is separate paper work. — precise source statement inspected](https://arxiv.org/pdf/1208.2130v2)
:::

:::proof "v5:ext:nps-distributional-conformal"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:planar-brownian-recurrence" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "200", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Polar punctures and conformal Brownian time change", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 224, endLine := 233 } }] }
%%%

*Polar punctures and conformal Brownian time change.*

Needed package: a closed discrete planar set is polar for two-dimensional Brownian motion; Brownian motion on C minus that set is recurrent. Under a complete conformal hyperbolic metric it is a nonexplosive time change, using stochastic completeness from a Ricci lower bound. Keep the filled-limit identification and root-law domination as paper work.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Task1 still marks this exact classical source/applicability pending; no external theorem admission is authorized merely because a theorem name sounds classical. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* No exact reference is cited at this step. Potential theory, conformal Brownian invariance and stochastic completeness must receive independent exact sources before external admission. — exact applicability or locator pending

Dependency verification pending: {bpref "v5:ext:polar-points-conformal-capacity"}[v5:ext:polar-points-conformal-capacity]. Shared local-conformal primitive nodes isolate polar punctures and stochastic completeness/potential theory; exact classical locators and time-change applicability remain pending, so this is not admitted as a verified input.

Dependency verification pending: {bpref "v5:ext:green-potential-theory"}[v5:ext:green-potential-theory]. Shared local-conformal primitive nodes isolate polar punctures and stochastic completeness/potential theory; exact classical locators and time-change applicability remain pending, so this is not admitted as a verified input.
:::

:::proof "v5:ext:planar-brownian-recurrence"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:bowditch-triangulation" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "201", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Bounded-geometry smooth bilipschitz triangulation", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 251, endLine := 261 } }] }
%%%

*Bounded-geometry smooth bilipschitz triangulation.*

For every kappa,chi>0 and dimension n there is lambda>0 such that every complete smooth n-dimensional Riemannian manifold with sectional curvatures in \[-kappa,kappa\] and convexity radius at least chi admits a lambda-bilipschitz smooth triangulation by regular Euclidean simplices with unit edges. Constants depend only on kappa,chi,n.

*Parameters and scope.* For every kappa,chi>0 and dimension n there is lambda>0 such that every complete smooth n-dimensional Riemannian manifold with sectional curvatures in \[-kappa,kappa\] and convexity radius at least chi admits a lambda-bilipschitz smooth triangulation by regular Euclidean simplices with unit edges. Constants depend only on kappa,chi,n. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

*Literature.* [Bowditch, Bilipschitz triangulations of riemannian manifolds, 11 April 2020, Definition p.1 and Theorem 1.1 p.2. The paper separately derives convexity from curvature/injectivity. — precise source statement inspected](https://bhbowditch.com/papers/triangulations.pdf)
:::

:::proof "v5:ext:bowditch-triangulation"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:ggn-finite-resistance" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "201", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite planar resistance bound", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 268, endLine := 281 } }] }
%%%

*Finite planar resistance bound.*

For every finite planar graph with unit edge conductances and maximum degree at most D, a uniformly sampled vertex rho has, for every k>=1, probability at least 1-c(D)^(-1) k^(-1/3) log k of admitting B with |B|<=c(D)^(-1)k and R\_eff(rho,V\\B)>=c(D)log k. If B=V the resistance is infinity.

*Parameters and scope.* For every finite planar graph with unit edge conductances and maximum degree at most D, a uniformly sampled vertex rho has, for every k>=1, probability at least 1-c(D)^(-1) k^(-1/3) log k of admitting B with |B|<=c(D)^(-1)k and R\_eff(rho,V\\B)>=c(D)log k. If B=V the resistance is infinity. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

*Literature.* [Gurel-Gurevich and Nachmias, Recurrence of planar graph limits, Lemma 3.6, arXiv:1206.0707v1, PDF p.11. — precise source statement inspected](https://arxiv.org/pdf/1206.0707)
:::

:::proof "v5:ext:ggn-finite-resistance"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:heat-semigroup-hyperbolic" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.CuspOpening.original_N1_fixed_time_quantitative_smoothing")
%%%
source := { document := "paper-v5", spans := #[{ page := "202", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Hyperbolic heat smoothing analytic package", text := some { path := "source/arxiv-v5/appK-cusp-cutoffs.tex", startLine := 309, endLine := 311 } }] }
%%%

*Hyperbolic heat smoothing analytic package.*

Needed for every complete curvature -1 surface: the conservative heat semigroup is positivity preserving, L^1 mass preserving and energy contractive; |grad P\_s u|^2<=exp(2s)P\_s|grad u|^2, and P\_t f^2-(P\_t f)^2=2 integral\_0^t P\_s|grad P\_\{t-s\}f|^2 ds. Brownian displacement at fixed time is bounded uniformly by lifting to H^2. These imply the paper's fixed-time Lipschitz bound; exact source locator is absent.

*Parameters and scope.* Needed for every complete curvature -1 surface: the conservative heat semigroup is positivity preserving, L^1 mass preserving and energy contractive; |grad P\_s u|^2<=exp(2s)P\_s|grad u|^2, and P\_t f^2-(P\_t f)^2=2 integral\_0^t P\_s|grad P\_\{t-s\}f|^2 ds. Brownian displacement at fixed time is bounded uniformly by lifting to H^2. These imply the paper's fixed-time Lipschitz bound; exact source locator is absent. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact time-one input used by the original Appendix K is the registered ClassicalHyperbolicHeatTimeOne proposition. The actual quotient output, truncation, Lipschitz, H1 energy, support and plateau estimates are proved on the original hyperbolic surface with that explicit classical source.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* The paper displays the analytic formulas at appK lines 343-362 but supplies no separate reference. A precise classical source and regularity extension to finite-area H^1 data remain to be verified. — exact applicability or locator pending
:::

:::proof "v5:ext:heat-semigroup-hyperbolic"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:bmz-positive-tree" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "202", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Measure-preserving positive BMZ tree encoding", text := some { path := "source/arxiv-v5/appL-cusp-opening.tex", startLine := 22, endLine := 27 } }] }
%%%

*Measure-preserving positive BMZ tree encoding.*

For n>=2 and prescribed nonnegative lengths L of n boundaries with a distinguished origin cusp, an open full-WP-measure subset of M\_\{0,n+1\}(0,L) is bijective under Spine to the disjoint union of positive angular/tree polytopes A\_t(L). Pushforward WP volume is the explicit product angular/simplex volume Vol\_t (factor 2^(n-2)). Section 2.5 and Lemmas 12-13 specify actual reconstruction and boundary/cusp gluing from the labels.

*Parameters and scope.* For n>=2 and prescribed nonnegative lengths L of n boundaries with a distinguished origin cusp, an open full-WP-measure subset of M\_\{0,n+1\}(0,L) is bijective under Spine to the disjoint union of positive angular/tree polytopes A\_t(L). Pushforward WP volume is the explicit product angular/simplex volume Vol\_t (factor 2^(n-2)). Section 2.5 and Lemmas 12-13 specify actual reconstruction and boundary/cusp gluing from the labels. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

*Literature.* [Budd, Meeusen and Zonneveld, arXiv:2512.09722v1, Theorem 1 and eq.(2), PDF pp.4-5; Lemmas 12-13 pp.19-20 and Section 2.5. The target-leaf modification, old/new identification and energy transport are paper work. — precise source statement inspected](https://arxiv.org/pdf/2512.09722v1)
:::

:::proof "v5:ext:bmz-positive-tree"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:htsphere-boundary-volume" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.DenseGeometry.htsphere_boundary_volume, WP.V5.DenseGeometry.htsphere_boundary_volume_proved")
%%%
source := { document := "paper-v5", spans := #[{ page := "203", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Genus-zero boundary-volume envelope", text := some { path := "source/arxiv-v5/appL-cusp-opening.tex", startLine := 63, endLine := 67 } }] }
%%%

*Genus-zero boundary-volume envelope.*

For N>=3 and all b\_i>=0, 1<=V\_\{0,N\}(2b\_1,...,2b\_N)/V\_\{0,N\}<=product\_i sinh(b\_i)/b\_i, with the continuous value one at b\_i=0. Thus bounded L gives 1-V\_\{0,N\}/V\_\{0,N\}(L,0^(N-1))<=C L^2 uniformly in N.

*Parameters and scope.* For N>=3 and all b\_i>=0, 1<=V\_\{0,N\}(2b\_1,...,2b\_N)/V\_\{0,N\}<=product\_i sinh(b\_i)/b\_i, with the continuous value one at b\_i=0. Thus bounded L gives 1-V\_\{0,N\}/V\_\{0,N\}(L,0^(N-1))<=C L^2 uniformly in N. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact original genus-zero sinh boundary comparison is proved on the specified Weil–Petersson family by the numerical volume identity, including zero boundary lengths. Existing verified source proof had remained classified as statement-only.

*Literature.* [Hide and Thomas, arXiv:2209.15568v3, Lemma 2.4, PDF p.6; the last scalar consequence is elementary. — precise source statement inspected](https://arxiv.org/pdf/2209.15568v3)
:::

:::proof "v5:ext:htsphere-boundary-volume"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:sobolev-gluing-conformal" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "204", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite conformal H1 gluing and zero extension", text := some { path := "source/arxiv-v5/appL-cusp-opening.tex", startLine := 111, endLine := 153 } }] }
%%%

*Finite conformal H1 gluing and zero extension.*

Needed local classical package: on actual piecewise smooth conformal surface charts, Sobolev traces that agree on each glued finite seam yield an H^1 function with additive energy and area measure; a function vanishing near a cut boundary extends by zero without changing norm/energy. Dirichlet energy is invariant under conformal changes in dimension two. Ideal corners require finite local energy and a valid removable/pasting argument.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Task1 still marks this exact classical source/applicability pending; no external theorem admission is authorized merely because a theorem name sounds classical. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Used in appL lines 124-153, appV lines 160-170, and appK lines 327-341. No exact trace/pasting source is cited, so a precise theorem covering these noncompact ideal charts is still to be verified. — exact applicability or locator pending
:::

:::proof "v5:ext:sobolev-gluing-conformal"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:gny-finite-puncture-index" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "208", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite-puncture conformal negative-index bound", text := some { path := "source/arxiv-v5/appV-dense-collapse.tex", startLine := 269, endLine := 285 } }] }
%%%

*Finite-puncture conformal negative-index bound.*

Let X be conformal to a compact Riemannian surface of genus gamma with a finite set of points removed. For the Dirichlet energy form on compactly supported Lipschitz functions and a positive nonatomic Radon measure sigma, Neg(E-sigma)>=c sigma(X)/(gamma+1), for one absolute c>0. The general Corollary 5.6 uses sigma^delta for signed measures; positivity absorbs the fixed delta into c.

*Parameters and scope.* Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

*Literature.* [Grigoryan, Netrusov and Yau, Eigenvalues of elliptic operators and geometric applications, Corollary 5.6, eq. (5.16), author manuscript p.38; domain Lip\_0 and finite-puncture extension checked. — precise source statement inspected](https://www.math.uni-bielefeld.de/~grigor/esceps.pdf)
:::

:::proof "v5:ext:gny-finite-puncture-index"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::proposition "v5:ext:cheeger-dirichlet" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "216", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — All-Dirichlet Cheeger inequality on a compact core", text := some { path := "source/arxiv-v5/appR-cuspidal-exclusion.tex", startLine := 95, endLine := 99 } }] }
%%%

*All-Dirichlet Cheeger inequality on a compact core.*

For a compact smooth Riemannian surface with boundary, lambda\_D>=h\_D^2/4, where h\_D is the infimum perimeter/area over smooth domains compactly contained in its interior. The form uses zero trace at every boundary. The paper's cusp-zero truncation and geodesic penalization are separate new proofs.

*Parameters and scope.* For a compact smooth Riemannian surface with boundary, lambda\_D>=h\_D^2/4, where h\_D is the infimum perimeter/area over smooth domains compactly contained in its interior. The form uses zero trace at every boundary. The paper's cusp-zero truncation and geodesic penalization are separate new proofs. Only the dimensions, curvature/convexity/degree bounds and fixed parameters explicitly specified in this external statement.

*Formalization boundary.* Task2 BLOCKED: The exact literature theorem is recorded, but no compatible Lean carrier for its geometric/analytic objects was found. A new theorem admission would still require the precise original manifold/graph/network/Sobolev or Brownian definitions; no arbitrary function, object value or new-result field is substituted. Task1 still marks this exact classical source/applicability pending; no external theorem admission is authorized merely because a theorem name sounds classical. Required definitions: Precise carrier and normalization named in the external statement A faithful predicate for each classical hypothesis Original-to-common-object identification required by its application

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Cheeger, A lower bound for the smallest eigenvalue of the Laplacian (1970), cited as Cheeger in references.tex; the exact all-Dirichlet variant and required boundary regularity need a source locator. — exact applicability or locator pending
:::

:::proof "v5:ext:cheeger-dirichlet"

External literature input only. The source check and remaining conditions are recorded in externalReference.

:::

:::lemma_ "v5:rev:lem:huang-retained" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.RetainedProof.retained_record_card_exact_deficit, WP.V5.Spectral.RetainedProof.original_retained_record_estimates_S2") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-carriers, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "224", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:huang-retained", citation := "S.2 — Retained records at a linear genus threshold", text := some { path := "source/arxiv-v5/appM-sublinear-trace.tex", startLine := 286, endLine := 324 } }] }
%%%

*S.2 — Retained records at a linear genus threshold.*

There is an absolute constant $`C` with the following properties, for
all integers $`R,n\ge0` and $`r=R+1`.


- \[(i)\] (\[HuangGap, Lemma 4.2, (2.42), (4.13)--(4.14) and the proof of Proposition 4.7, in particular (4.26)\])
Let $`e` be a retained record of deficit $`\delta\le R` for a carrier type
of complexity $`m` and a pattern, and put $`t=R+m+1`. If
$`g\ge[Ct]^Cs`, then the contribution of $`e` to the pattern kernel
differs from its canonical expansion through local order
$`J_{\rm loc}=R-\delta` by at most
$$`
 g^{-R-1}s^{A_{\rm out}+J_{\rm loc}+1}[Ct]^{Ct}(1+\Lambda)^{2t}e^{\Lambda}
 \le g^{-R-1}s^{R+2}[Ct]^{Ct}(1+\Lambda)^{2t}e^{\Lambda}.
`
The number of records of deficit $`\delta` is at most
$`b(\delta+3)^{2(b-1)}\le[Ct]^{Ct}`.

- \[(ii)\] (\[HuangGap, (4.10) and proof of Proposition 4.7\])
The nonseparating kernel has no omitted records, and for $`g\ge[Cr]^Cs`
and $`x\ge0`,
$$`
 \Bigl|U_{g,n}(x)-\phi(x)^2-\sum_{j=1}^Rg^{-j}u_{j,n}(x)\Bigr|
 \le g^{-R-1}s^{R+1}[Cr]^{Cr}(1+x)^{2R+2}e^{x}.
`

- \[(iii)\] (\[HuangGap, (4.11) and proof of Proposition 4.7\])
A retained separating endpoint $`(h_0,a_0)` of deficit $`\delta\le R` has
$`a_0\le\delta+1`, and for $`g\ge[Cr]^Cs` and $`x\ge0` its contribution to
$`S_{g,n}(x)` differs from its canonical expansion through order
$`R-\delta` by at most
$$`
 g^{-R-1}s^{a_0+R-\delta+1}[Cr]^{Cr}(1+x)^{2R+2}e^{x}
 \le g^{-R-1}s^{R+2}[Cr]^{Cr}(1+x)^{2R+2}e^{x}.
`

In all three parts the genus threshold is linear in $`s`. The quadratic
term $`Cs^2` in the thresholds of \[HuangGap, Proposition 4.7 and
Theorem 4.8\] enters only through the omitted records, that
is, through \[HuangGap, Lemma 4.6\].

*Parameters and scope.* Absolute C,all R,n>=0,s=n+1;retained carrier deficit<=R,linear thresholdg>=\[Ct\]^Cs;nonseparating and retained separating endpoints haveg>=\[C(R+1)\]^Cs.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The same retained record catalogue realizes all three original S.2 bounds with one constant, the exact threshold, each original s exponent and the original exact-deficit counting coefficient. The three old ordinary volume and analytic inputs remain visible.
:::

:::proof "v5:rev:lem:huang-retained"

Original Huang proof inputs: Lemma4.2,(2.42),(4.13)–(4.14),(4.26); nonseparating(4.10),separating(4.11). Product of shifted-volume error and prefactor; quadratic cusp threshold enters only omitted tails,which this node does not assert.

:::

:::lemma_ "v5:rev:lem:huang-trace" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.AmbientSpectral.actual_original_compressed_polynomial_trace, WP.V5.AmbientSpectral.actual_original_polynomial_spectral_readout, WP.V5.AmbientSpectral.actual_original_removed_trace_with_leading_measure, WP.V5.AmbientSpectral.huang_bruin_height_admissible") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "224", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:huang-trace", citation := "S.3 — The compressed trace identity", text := some { path := "source/arxiv-v5/appM-sublinear-trace.tex", startLine := 335, endLine := 387 } }] }
%%%

*S.3 — The compressed trace identity.*

(\[HuangGap, Lemma 5.2, Theorem 5.3, (5.23), (5.30), (5.44)\], restated in \[HuangGap, (6.1)--(6.2)\].)
Let $`X` be a complete finite-area hyperbolic surface of genus $`g`
with $`n\ge1` cusps and no orbifold points, and let $`A_X` be the bounded
self-adjoint operator with Laplace multiplier $`f(r(\lambda))`, where
$`r(\lambda)=\sqrt{\lambda-1/4}` for $`\lambda\ge1/4` and
$`r(\lambda)=i\sqrt{1/4-\lambda}` for $`0\le\lambda<1/4`. The constant
eigenfunction has $`A_X`-eigenvalue $`a`, and the spectrum in
$`[1/4,\infty)` is mapped into $`[0,1]`. For an integer $`Q\ge1` put
$$`
 Y_Q=3e^{LQ},
`
and let $`\chi_Q` be the indicator of $`X(Y_Q)`, the complement of the
$`n` width-one cusp regions $`\{y>Y_Q\}`; these regions are embedded,
pairwise disjoint and of area $`1/Y_Q` each. For a real polynomial $`p`
of degree at most $`Q` with $`p(0)=0`, write $`p=\sum_tc_tx^t` and
$`H_p=\sum_tc_th^{*t}`, so that $`\operatorname{supp}H_p\subset[-LQ,LQ]`
and $`\widehat{H_p}=p\circ f`. Then $`\chi_Qp(A_X)\chi_Q` is trace class and
$$`
 \tau_{X,Q}(p):=\operatorname{Tr}\bigl(\chi_Qp(A_X)\chi_Q\bigr)
 =\Bigl(\operatorname{area}(X)-\frac n{Y_Q}\Bigr)\mathcal I(p)
   +n\mathcal P_{Y_Q}(p)+\mathcal O_X(H_p),
`
where
$$`
 \mathcal I(p)=\frac1{4\pi}\int_{\mathbb R}r\tanh(\pi r)\,p(f(r))\,dr,
 \qquad
 \mathcal P_Y(p)=2\int_0^{LQ}K_{H_p}(\rho)\cosh(\rho/2)
      \,\mathsf H_{\lfloor2Y\sinh(\rho/2)\rfloor}\,d\rho,
`
$`K_H` is the radial kernel with Abel transform $`H`
\[HuangGap, (5.14)--(5.15)\] and $`\mathsf H_m=\sum_{k=1}^mk^{-1}`,
$`\mathsf H_0=0`. The identity holds for every such surface, with no
genus or cusp condition. Spectrally,
$$`
 \tau_{X,Q}(p)=\sum_jp(f(r_j))\|\chi_Qu_j\|_2^2
 +\frac1{4\pi}\sum_{b=1}^n\int_{\mathbb R}p(f(r))
     \|\chi_QE_b(\cdot,\tfrac12+ir)\|_2^2\,dr,
`
with absolute convergence, over an orthonormal eigenbasis $`u_j` with
spectral parameters $`r_j` and the Eisenstein series $`E_b`. In
particular $`\tau_{X,Q}(p)\ge0` when $`p\ge0` on the spectrum of $`A_X`,
and for $`p=x\widetilde p`,
$$`
 |\tau_{X,Q}(p)|\le\|\widetilde p\|_{[0,a]}\,\tau_{X,Q}(x).
`
The constant eigenfunction has retained mass
$`1-n/(\operatorname{area}(X)Y_Q)`, so removing its spectral projection
subtracts exactly $`(1-n/(\operatorname{area}(X)Y_Q))\,p(a)` from
$`\tau_{X,Q}(p)`, and the remaining compression is still positive for
$`p\ge0` on $`[0,a]`.

*Parameters and scope.* Every complete finite-area no-orbifoldX,n>=1,Q>=1,real p degree<=Q,p(0)=0;YQ=3e^(LQ);absolute spectral expansion includes Eisenstein integral,all eigenfunctions and constant retained mass;no genus threshold.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. On the original surface and actual cutoff, the compressed polynomial trace is trace class, with the exact geometric equality, absolutely convergent original discrete and full-line Eisenstein expansion, original constant removal, positivity and N\_\* norm bound. The actual native kernel and coefficient inputs are explicit ordinary fixed-surface spectral facts.
:::

:::proof "v5:rev:lem:huang-trace"

Original Huang Lemma5.2/Thm5.3,(5.23),(5.30),(5.44),restated(6.1)–(6.2). Spectral positivity and domination follow from positive multiplier; exact constant projection subtraction retains positivity.

:::

:::lemma_ "v5:rev:lem:huang-deterministic" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.ActualTraceDeterministic.original_deterministic_trace_input") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "225", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:huang-deterministic", citation := "S.4 — Deterministic bounds on the identity and parabolic terms", text := some { path := "source/arxiv-v5/appM-sublinear-trace.tex", startLine := 389, endLine := 403 } }] }
%%%

*S.4 — Deterministic bounds on the identity and parabolic terms.*

(\[HuangGap, Proposition 5.4\], restated in \[HuangGap, (6.3)\].)
There are finite constants $`I_f,J_f,b_f\ge0`, depending only on the
multiplier $`(h,f)` and $`L`, such that for every integer $`Q\ge1` and
every real polynomial $`p=x\widetilde p` of degree at most $`Q`,
$$`
 |\mathcal I(p)|\le I_f\|\widetilde p\|_{[0,1]},\qquad
 |\mathcal P_{Y_Q}(p)|\le J_fQ^2\|\widetilde p\|_{[0,1]},\qquad
 |\mathcal P_{Y_Q}(x)|\le b_fQ.
`
These bounds involve only the values of $`\widetilde p` on the real
spectral image $`[0,1]`, assign no sign to the parabolic term, and are
independent of the surface.

*Parameters and scope.* Finite I\_f,J\_f,b\_f>=0 only depend onfixed multiplierh,f,L;every Q>=1 andp=x ptilde degree<=Q;independent ofsurface.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original fixed multiplier supplies its exact identity, parabolic and exceptional leading trace terms on the actual spectral measure. The three S.4 deterministic bounds use the common support, stated real-spectrum norm and constants. The adjacent compressed trace identity is a separate original statement. The exact root is standard-axiom only.
:::

:::proof "v5:rev:lem:huang-deterministic"

Original Huang Prop5.4,(6.3),real spectral image\[0,1\] only;parabolic term has no asserted sign.

:::

:::lemma_ "v5:rev:lem:huang-retained-mass" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.RetainedMassSource.source_retained_mass_all_cusps, WP.V5.Spectral.RetainedMassSource.ambient_normalized_eigenfunction_retained_tail, WP.V5.AmbientTransfer.enumerated_retained_mass") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "225", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:huang-retained-mass", citation := "S.5 — Retained mass, uniformly in the cusp number", text := some { path := "source/arxiv-v5/appM-sublinear-trace.tex", startLine := 405, endLine := 420 } }] }
%%%

*S.5 — Retained mass, uniformly in the cusp number.*

(\[HuangGap, Lemma 6.5\].)
Fix $`0<\varepsilon<1/4`. If $`\psi` is an $`L^2`-normalized
eigenfunction of $`\Delta_X` with eigenvalue
$`0<\lambda\le1/4-\varepsilon`, then for every integer $`Q\ge1`
$$`
 \|\chi_Q\psi\|_2^2\ge1-e^{-2\sqrt\varepsilon\,LQ}.
`
The estimate includes residual eigenfunctions and is uniform in the
surface $`X`, in $`g` and in the number $`n` of cusps: the proof bounds the
mass of $`\psi` above height $`3e^{LQ}` in each cusp by
$`e^{-2\sqrt\varepsilon LQ}` times its mass above height $`3`, and the
height-three regions are pairwise disjoint, so their total mass is at
most one.

*Parameters and scope.* Every fixed epsilon in(0,1/4),all unit L2 eigenfunctions0<lambda<=1/4-epsilon,including residual,all Q>=1;uniform X,g,n.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Original J.7 on the actual labeled cusp surface, including the residual zero Fourier mode and the no-cusp case. The C² proof retains the exact exponential factor and has only the three standard kernel axioms. Same-source ambient/WP atlas interfaces remain explicit and uninstantiated.
:::

:::proof "v5:rev:lem:huang-retained-mass"

Original Huang Lemma6.5;sum individual cusp estimates weighted by disjoint height3 masses.

:::

:::lemma_ "v5:rev:lem:huang-coefficients" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Spectral.original_sublinear_huang_coefficient_bound") (uses := "v5:def:huang-multiplier, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "225", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:huang-coefficients", citation := "S.6 — Coefficient bound", text := some { path := "source/arxiv-v5/appM-sublinear-trace.tex", startLine := 422, endLine := 435 } }] }
%%%

*S.6 — Coefficient bound.*

(\[HuangGap, Lemma 6.7\].)
There are an integer $`D_0\ge2` and a constant $`C_0\ge2`, depending only
on the multiplier, such that for all integers $`j\ge2`, $`Q,n\ge1` and
every real polynomial $`p=x\widetilde p` of degree at most $`Q`,
$$`
 |\omega_{j,n}(p)|\le s^j[C_0(Q+j)]^{D_0j}\|\widetilde p\|_{[0,a]}.
`
No condition relates $`g`, $`j` and $`Q`: the bound is obtained by
interpolating the coefficient polynomial in the cusp variable from an
auxiliary genus limit at the cusp counts $`1,\dots,j+1`, and no
finite-genus remainder at the actual cusp count is extrapolated.

*Parameters and scope.* D0>=2 integer,C0>=2 depend only multiplier;all j>=2,Q,n>=1,real p=x ptilde degree<=Q;no genus hypothesis.

*Formalization boundary.* The sublinear bound uses the native WP boundary integrals and a common pair of constants at least two, uniformly in the printed degrees and cusp counts.
:::

:::proof "v5:rev:lem:huang-coefficients"

Original Huang Lemma6.7;interpolate canonical coefficient polynomial using auxiliary genus limit with cusp counts1..j+1. Actual finite-genus remainders are not extrapolated.

:::

:::theorem "v5:ext:boundary-volume-majorant" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_boundary_majorant")
%%%
source := { document := "paper-v5", spans := #[{ page := "227", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive boundary polynomials and the uniform exponential volume majorant", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 39, endLine := 48 } }] }
%%%

*Positive boundary polynomials and the uniform exponential volume majorant.*

For every stable (g,n) and nonnegative boundary lengths, $`1\le V_{g,n}(\mathbf L)/V_{g,n}\le\prod_i\sinh(L_i/2)/(L_i/2)\le\exp(\sum_iL_i/2)`, with quotient value one at zero. The lower bound and coordinatewise monotonicity follow from the nonnegative WP boundary-polynomial coefficients.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. Conditional numerical PsiTheory / explicitly supplied classical WP geometry and intersection realization only. No actual moduli instance or joint geometry is constructed; finite KMZ/WP polynomial data are classical normalization assumptions, not new asymptotic fields.

*Literature.* [HTLargeN — Lemma2.5, using Theorem2.1 and bracket upper bound Lemma2.3 — Primary-source statement and its indicated Taylor-series derivation inspected.](https://arxiv.org/html/2312.11412v4#S2)
:::

:::proof "v5:ext:boundary-volume-majorant"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:huang-every-fiber-integration" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Borel every-fiber rooted carrier integration", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 67, endLine := 81 } }] }
%%%

*Borel every-fiber rooted carrier integration.*

The single normalized-carrier rooted WP integration formula uses the fiber average formed from the same orbifold WP measure as the volume. The fiber statistics are Borel in boundary lengths and defined on every fiber; bounded invariant Borel fiber functions may be inserted. The cited root formula requires a stable complementary component and its original genus conditions.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* Task2 BLOCKED: Actual simultaneous instance and normalization/carrier-construction obligations remain distinct. Full planar every-fibre/perimeter/area source package is not proved by the existence of an interface type. Reviewed component producers exist on the actual specified objects. Ordinary common realizations remain uninstantiated; no entire target is claimed from these components.

*Literature.* HuangGap §3.3 (3.23), after (3.25), Proposition3.4 (3.29), arXiv2611.01477v1. Ordered two-carrier integration and extension to all stable genera are separate paper-new nodes.
:::

:::proof "v5:ext:huang-every-fiber-integration"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:huang-normalized-carrier" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Geometry and reconstruction of one normalized carrier", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 100, endLine := 118 } }] }
%%%

*Geometry and reconstruction of one normalized carrier.*

If an interior geodesic fills a normalized carrier of complexity m, then boundary length<=2 ell\_gamma, area=2pi m<=4 ell\_gamma, and ell\_gamma>=pi m/2. Gluing to stable exterior components, allowing self-paired slots, reconstructs the carrier; intrinsic and ambient primitivity agree. If the carrier is the whole ambient (g,n) surface, substitute $`m=2g+n-2` in the same inequality; this excludes a whole carrier at fixed length once that complexity grows.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* Task2 BLOCKED: No new SAME-every-fibre orbifold WP realization/Borel statement is proved by this13. Retain existing independent partial fibre results. This packet does not assert the full complexity/lower-length/finite-type and every-fibre compound as one admission-free-TYPE whole producer.

*Literature.* [HuangGap — Lemma 3.3, (3.22), §3.3; fiber measure (3.23), paragraph after (3.25) — Primary-source Lemma3.3 and Prop3.4 inspected. No two-carrier or union-graph extension is imported.](https://arxiv.org/html/2611.01477v1)
:::

:::proof "v5:ext:huang-normalized-carrier"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:geodesic-uniqueness" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Stage1.OriginalGeodesics.periodic_geodesic_eq_shift_of_freelyHomotopic, WP.V5.Stage1.OriginalGeodesics.periodic_geodesic_trace_eq_of_freelyHomotopic, WP.V5.Stage1.OriginalGeodesics.no_periodic_geodesic_in_disk, WP.V5.Stage1.OriginalGeodesics.no_periodic_geodesic_in_cusp, WP.V5.Stage1.OriginalGeodesics.primitive_class_eq_in_annulus, WP.V5.Stage1.OriginalGeodesics.isometric_line_contains_metric_segment")
%%%
source := { document := "paper-v5", spans := #[{ page := "230", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniqueness of hyperbolic geodesics and annular cores", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 271, endLine := 279 } }] }
%%%

*Uniqueness of hyperbolic geodesics and annular cores.*

Each essential nonperipheral free homotopy class on a complete hyperbolic surface contains at most one closed geodesic; disks and cusp neighborhoods contain no closed geodesic, and a primitive geodesic in an annulus equals its core. A geodesic segment in H with endpoints on one geodesic axis is contained in that axis.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Original periodic quotient geodesics in the same free class agree up to phase. There are no such closed geodesics in geometric disks or actual cusps. Primitive annular loops give the same unoriented class, and an isometric line contains the entire common metric segment. The actual covering and geometry proofs use only Lean standard axioms.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Source states these standard facts but gives no precise literature locator. Exact general-surface applicability and formal-library match remain to be supplied.
:::

:::proof "v5:ext:geodesic-uniqueness"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:fixed-genus" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.fixedGenusCuspScale, WP.Task2.CoefficientsWindows.fixed_genus_cusp_asymptotic, WP.Task2.CoefficientsWindows.fixed_genus_marked_radius")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Manin–Zograf fixed-genus cusp asymptotics", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 137, endLine := 148 } }] }
%%%

*Manin–Zograf fixed-genus cusp asymptotics.*

For every fixed integer $`g\ge0` there is $`B_g>0` such that $`V_{g,n}=(2\pi^2)^{3g+n-3}x_c^{-n}n!(n+1)^{(5g-7)/2}(B_g+O_g((n+1)^{-1/2}))` as n tends to infinity. The genus is fixed; no uniformity in g is supplied. Consequently every fixed-order stable generating series $`\Phi_g^{(p)}` has radius $`x_c` and is analytic for $`|x|<x_c`: differentiation only multiplies its critical coefficients by a fixed polynomial. The unmarked series $`\Phi_g` is used here for $`g\ge2`; for g=0,1 the usual unstable initial terms are omitted and every admissible fixed derivative has the same radius.

*Parameters and scope.* A fixed integer genus g>=0; the cusp number tends to infinity through stable pairs A fixed nonnegative derivative order p for a stable generating series; unmarked Phi\_g used only g>=2

*Formalization boundary.* The fixed-genus estimate is proved for the original cusp volume and normalization. The inverse-square-root order is sharp in general, as the original genus-two volume has a nonzero first correction. The marked-radius theorem covers all natural g,p, including unstable prefixes, with complex summability inside the critical radius, real nonsummability outside, and analyticity of the same generating series. P and G retain the explicit WP realization boundary.

*Literature.* [Manin–Zograf, Theorem 6.1](https://www.numdam.org/item/10.5802/aif.1764.pdf#page=11) [Hide–Thomas, Theorem 2.4, for the WP normalization](https://arxiv.org/html/2312.11412v4#S2)
:::

:::proof "v5:ext:fixed-genus"

The local expansion at the critical point and the pole coefficient estimate give the normalized remainder. The fixed marking is removed by the exact factorial normalization.

:::

:::theorem "v5:ext:hide-thomas-bounded-boundaries" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fixed-genus bounded-boundary cusp asymptotics", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 145, endLine := 148 } }] }
%%%

*Fixed-genus bounded-boundary cusp asymptotics.*

For fixed g,k, $`V_{g,n}(L_1,\ldots,L_k)/V_{g,n}=\prod_iI_0(j_{0,1}L_i/(2\pi))+O_g(n^{-1/4}\prod_i\cosh(L_i/2))`. In particular the relative boundary factor limit is uniform on every fixed finite length box; no genus-uniform error is supplied.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* Task2 BLOCKED: Primary Hide-Thomas Theorem1.5 displays O\_g, while its proof tail has O\_k and Theorem1.6 has a separate growing-k hypothesis k(n)<=log(n)/8. This does not justify a threshold uniform in all k and unbounded length tuples. The faithful fixed-g,k,L0 limit component has threshold allowed to depend on g,k,L0 and epsilon; it is not the complete displayed rate. Required definitions: Verified exact Hide-Thomas Theorem1.5 common constant dependence and length range Full actual boundary volume error with n^-1/4 product-cosh bound

*Literature.* [HTLargeN — Theorem 1.5, arXiv:2312.11412v4 — Primary-source statement inspected.](https://arxiv.org/html/2312.11412v4#S1.SS3)
:::

:::proof "v5:ext:hide-thomas-bounded-boundaries"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:local-sobolev-poincare" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "235", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform local Poincare and trace estimates in bounded geometry", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 291, endLine := 304 } }] }
%%%

*Uniform local Poincare and trace estimates in bounded geometry.*

On fixed-radius normal balls in a surface with uniformly bounded curvature and injectivity radius bounded below away from zero, local averages satisfy the norm and graph-energy estimates displayed in the source, uniformly over disjoint fixed-size nets. The fixed exterior cusp annulus also controls its boundary trace by local mass and energy.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* Task2 BLOCKED: No public jointly realized H1/form-domain, surface Rayleigh quotient, cusp regularization/filling operator and actual Laplacian/min-max count exists. A theorem about an arbitrary Hilbert form or an invented eigenvalue function would not state this geometric target. Required definitions: Genuine surface Sobolev/form-domain and Laplace quadratic form Funnel model embeddings, compact trial states and support radius/cusp-height bounds Conformal cusp filling, H1 extension/trace, nets and inverse collar data Actual positive spectrum counted with residual modes and multiplicities

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* No exact theorem/textbook locator supplied in the paper; keep the precise Sobolev/trace applicability pending rather than accept the entire paper bounded-geometry count as external.
:::

:::proof "v5:ext:local-sobolev-poincare"

Independent input; no proof of the paper-specific application is asserted.

:::

:::proposition "v5:eq:regularized-negative-phase" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount.actual_scattering_real_divisor, WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount.actual_scattering_real_divisor_count, WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount.actual_scattering_halfplane_divisor_count_of_regular_complement, WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount.actual_width_one_determinant_denominator_ge, WP.V5.Stage1.RegularizedHeat.Classical.actual_residual_pole_decomposition") (uses := "v5:eq:regularized-measure")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-negative-phase", citation := "V.11 — The residual-pole decomposition of the scattering phase", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 483, endLine := 487 } }] }
%%%

*V.11 — The residual-pole decomposition of the scattering phase.*

In width-one coordinates, $`-\phi_X'/\phi_X(1/2+ir)=2\log b_1+S_+(r)-\sum_{j=1}^{M_X}2d_j/(d_j^2+r^2)`, with $`b_1\ge1`, $`S_+\ge0`, residual poles $`s_j\in(1/2,1]`, $`d_j=s_j-1/2`, counted with determinant pole orders.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial registration recorded the statements before their proofs. The actual scattering determinant has a finite real pole divisor on (1/2,1\] of total multiplicity at most 2g+n−2. The full right-half-plane dictionary follows from meromorphic order at least zero on the complementary region. Width-one geometry gives the first possible denominator bound. The full phase decomposition is still a registered classical admission, and the Dirichlet leading term and nonnegative remainder have not been derived in Lean. The real divisor makes no assertion of a scalar pole at s=1.

*Literature.* [HTMany — Lemma3.3 and Section5, arXiv2410.06093v2](https://arxiv.org/html/2410.06093v2) [HuangGap — Lemma5.2](https://arxiv.org/html/2611.01477v1)
:::

:::proof "v5:eq:regularized-negative-phase"

Use the classical scattering determinant decomposition and the width-one denominator bound.

:::

:::theorem "v5:ext:scattering-residual-data" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Simple residual poles and their Gram residues", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 491, endLine := 506 } }] }
%%%

*Simple residual poles and their Gram residues.*

For a cofinite width-one cusp surface, the scattering matrix has simple poles in Re s>1/2 precisely at residual spectral parameters. Its residue is a nonzero scalar multiple of the Gram matrix of residual eigenfunctions zeroth Fourier coefficients, so its rank is bounded by the residual eigenspace dimension; the constant eigenfunction gives a rank-one pole at s=1.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Task2 BLOCKED: The genuine residual spectrum and order bound use the already registered classical inputs. The full original Laurent matrix and the one-cusp determinant are proved. The literal universal determinant-pole assertion at s=1 is false. The minimum missing target is G 1 ≠ 0 for the actual holomorphic bordered determinant in actual\_zero\_scattering\_bordered\_residue. On the torsion-free four-cusp surface Gamma\_0(6)\\H, the four global simple zeta poles in the determinant formula cancel four local simple zeros. The determinant is holomorphic and nonzero at 1, so G 1 = 0. See Friedman–Jorgenson–Smajlović, arXiv:1607.08053, Example 2, and the V.4 counterexample record. The checked upper bound for actual determinant poles and its applications to (V.11)–(V.12) remain available. Required definitions: The literal universal determinant-pole assertion at s=1 is false. The minimum missing target is G 1 ≠ 0 for the actual holomorphic bordered determinant in actual\_zero\_scattering\_bordered\_residue. On the torsion-free four-cusp surface Gamma\_0(6)\\H, the four global simple zeta poles in the determinant formula cancel four local simple zeros. The determinant is holomorphic and nonzero at 1, so G 1 = 0. See Friedman–Jorgenson–Smajlović, arXiv:1607.08053, Example 2, and the V.4 counterexample record. The checked upper bound for actual determinant poles and its applications to (V.11)–(V.12) remain available.

*Literature.* [Iwaniec — Chapter6](https://doi.org/10.1090/gsm/053) [Hejhal — Volume2, Chapter6](https://doi.org/10.1007/BFb0061302)
:::

:::proof "v5:ext:scattering-residual-data"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:otal-rosas-small-count" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.Classical.actual_full_small_point_count")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The topological bound on small eigenvalue multiplicities", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 505, endLine := 508 } }] }
%%%

*The topological bound on small eigenvalue multiplicities.*

A connected finite-area hyperbolic surface of signature (g,n) has at most $`2g+n-2` eigenvalues in \[0,1/4), counted with multiplicity and including zero. In particular its total residual eigenspace dimension is bounded by this number.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial registration recorded the statements before their proofs. The exact previously reviewed Otal-Rosas full actual point-spectrum bound on \[0,1/4), including zero and all multiplicities, for the same closed differential Laplacian and actual negative Euler. Residual eigenspaces are subspaces of those actual eigenspaces. This is the full finite-area compact-or-cusped classical input, not a cuspidal-only or positive-only sequence. No WP family, current-paper count estimate or new statistical conclusion is a premise. The existing source node uses \[0,1/4); no endpoint strengthening to \[0,1/4\] is asserted.

*Literature.* [OtalRosas — As recalled in Hide–Thomas, Theorem1.1, arXiv2410.06093v2 — Primary recalling theorem explicitly inspected, including its \[0,1/4) convention.](https://arxiv.org/html/2410.06093v2)
:::

:::proof "v5:ext:otal-rosas-small-count"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:hyperbolic-plane-mellin" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.hyperbolic_plane_mellin_density, WP.V5.Stage1.RegularizedHeat.hyperbolic_plane_mellin_density_proved, WP.V5.Stage1.RegularizedHeat.plane_fermi_logarithmic_integral_closed_form")
%%%
source := { document := "paper-v5", spans := #[{ page := "244", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The hyperbolic-plane Mellin determinant constant", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 693, endLine := 700 } }] }
%%%

*The hyperbolic-plane Mellin determinant constant.*

The Mellin continuation of the hyperbolic-plane heat density defines zeta\_H with $`-\zeta_H'(0)=E_{\mathbb H}=(4\zeta_R'(-1)-1/2+\log(2\pi))/(4\pi)`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original hyperbolic-plane Mellin continuation and its exact unshifted determinant density at zero use only standard axioms. The literal Fermi log integral is evaluated by its absolutely integrable cosine kernel, Bose Mellin transform and its zeta bracket. The old named admission is replaced by this proof.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* NaudDet, Section2, arXiv2301.09965v4. Paper provides section locator; direct normalization verification remains pending.
:::

:::proof "v5:ext:hyperbolic-plane-mellin"

Independent input; no proof of the paper-specific application is asserted.

:::
