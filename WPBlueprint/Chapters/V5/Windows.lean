import Papers.WP.Proof.Local.ActualLeadingProfile
import Papers.WP.Proof.Local.ActualEndpointTransfer
import Papers.WP.Proof.Local.ActualOrderedPairUnfolding
import Papers.WP.Proof.Local.ActualCuspOrbitals
import Papers.WP.Proof.Local.ActualJointOverlap
import Papers.WP.Proof.Spectral.ActualJointIsolationWindow
import Papers.WP.Proof.Local.ActualJointDisjointCuts
import Papers.WP.Proof.Spectral.ActualJointSelbergLimits
import Papers.WP.Proof.Spectral.ActualJointFixedEnergy
import Papers.WP.Proof.Spectral.ActualJointSpectralLaw
import Papers.WP.Proof.Spectral.ActualJointHeatLimits
import Papers.WP.Proof.Spectral.ActualJointEnergyTail
import Papers.WP.Proof.Spectral.ActualJointHierarchyBounds
import Papers.WP.Proof.Spectral.ActualJointMeanEstimates
import Papers.WP.Proof.RandomGeometry.ActualJointDenseCaps
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ActualJointPoleAndHeat
import Papers.WP.Proof.RandomGeometry.ActualPositiveOrbitalEstimates
import Papers.WP.Proof.RandomGeometry.ActualPositiveProfileEstimates
import Papers.WP.Proof.Spectral.Huang.JointCompletion.ActualJointLayers
import Papers.WP.Proof.Spectral.Huang.JointCompletion.ActualJointRooted
import Papers.WP.Proof.Spectral.Huang.JointCompletion.ActualJointHeatBounds
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ShortCoreIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCuspBounds
import Papers.WP.Proof.Statements
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveLowTail.ActualJoint
import Papers.WP.Proof.Spectral.Huang.JointCompletion.Canonical
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.AllTransfer
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.AllTransferUniform
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.CommonLimit
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.CuspAllTransfer
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.CuspCommonLimit
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.CuspOrbitalLimit
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCountBorel
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCountCanonical
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCountClosed
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.PositiveApplication
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.TraceCanonical
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.TraceSupportLength
import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointPower
import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointSimple
import Papers.WP.Proof.Coefficients.V5CapProductTails.UniformTruncation
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.CoefficientTransfer
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.ClassifiedStableMassLower
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.FixedStableMassPrefix
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.LeadingCapMass
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.MarkedPointMass
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableAllocationLower
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableGraphMassScale
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableMarkWindowMass
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.UniformLeadingCapMass
import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.SimpleWeightLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.WeightLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.EndpointProduct
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.StableFiniteLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.StableLimit
import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Literal
import Papers.WP.Proof.Coefficients.V5StableGenusGamma.ActualValue
import Papers.WP.Proof.Combinatorics.CarrierCut.Edges
import Papers.WP.Proof.Combinatorics.CarrierFamily.OrbitAdapter
import Papers.WP.Proof.Combinatorics.CarrierFamily.SourceEquations
import Papers.WP.Proof.Combinatorics.CutClassified.Partition
import Papers.WP.Proof.Combinatorics.LeadingLimit.Uniform
import Papers.WP.Proof.Combinatorics.ProfileAggregate.Exponent
import Papers.WP.Proof.Combinatorics.ProfilePower.Compact
import Papers.WP.Proof.Combinatorics.TwoRootLeading.Exhaustive
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.CanonicalPrintedCarrier
import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.ActualWeakRadialHardy
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.EndpointWaist
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.ExactEndpointPairs
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.OneEdgeEndpoint
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat
import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.CuspEndpoint
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OriginalAllDensityTail
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OriginalPositiveDensityTail
import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Complete
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.CuspEndpoint
import Papers.WP.Proof.Local.ActualCutFullSupport.Records
import Papers.WP.Proof.Local.DenseCarrierOverlap.Overlap
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalCarrierInterior
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalFilledJointCut
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalNonsimplePairJointCut
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalPrescribedFilledPair
import Papers.WP.Proof.Local.DisjointPairTemplate.CanonicalSourceOrbit
import Papers.WP.Proof.Local.NonsimpleFirstMean.Source
import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedCoefficientIntegral
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedSourceEnvelope
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedSourceEnvelopeIntegral
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Predicate
import Papers.WP.Proof.Local.TwoRootSlots.Labels
import Papers.WP.Proof.Probability.SignedRadonPairingExt
import Papers.WP.Proof.Spectral.ActualCuspDenseComplex.SignedJacobianSimpleMean
import Papers.WP.Proof.Spectral.ActualFilledWeakArray.Whole
import Papers.WP.Proof.Spectral.ActualGeneralFilledNormalH1.Whole
import Papers.WP.Proof.Spectral.ActualInverseCollarClean.Whole
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.NNRealCompact
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.SourceExistence
import Papers.WP.Proof.Spectral.ActualSignedRadon.Pair
import Papers.WP.Proof.Spectral.ClosedSurfaceLowCount.Source
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafTrials
import Papers.WP.Proof.Spectral.CriticalScattering.Phase
import Papers.WP.Proof.Spectral.FixedEnergy.CanonicalFixedEnergyLimits
import Papers.WP.Proof.Spectral.FixedEnergy.CompactLowCount
import Papers.WP.Proof.Spectral.FixedEnergy.IsolatedPantsLowerCount
import Papers.WP.Proof.Spectral.FixedEnergy.LiteralPantsAndSpectrum
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpCoarsening
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpCut
import Papers.WP.Proof.Spectral.FixedEnergy.PantsIsolationSharpWindow
import Papers.WP.Proof.Spectral.FixedEnergy.UniformIsolatedPants
import Papers.WP.Proof.Spectral.Huang.ActualDenseFullL1.OriginalEndpoint
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.NonleadingPositive
import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.ExactVolume
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.MixedMoment
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.PhysicalCut
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Signed
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutFibre
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutKernel
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutLifts
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutSupport
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairRootedBound
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairShapeWP
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.CanonicalActualPairWP
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairFibre
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairWP
import Papers.WP.Proof.Spectral.Huang.ActualPairLeading.AttachmentProduct
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.ExactPlanarProduct
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.ExactWP
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingDense
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingPositive
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.NonleadingPositive
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.PositiveSignedCutProduct
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.PositiveSignedDisjoint
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.SignedDense
import Papers.WP.Proof.Spectral.Huang.ActualPhysicalFamily.Whole
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Density
import Papers.WP.Proof.Spectral.Huang.AmbientCuspParameterEndpoint.Source
import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.CuspTransferLimit
import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.CuspTransferOperator
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Source
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.CharacterizationUnique
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.Physical
import Papers.WP.Proof.Spectral.Huang.JointCompletion.Source
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCount
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.UniformTrace
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTransferError.Actual
import Papers.WP.Proof.Spectral.Huang.RecordSource.CanonicalTypedCarrierIntegrals
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleKernel
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleLengthLaw
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleOrbitalIntegral
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalStableGenusRootedIntegration
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalStableGenusTorus
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Actual
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Definitions
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Fibre
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.PrintedFibre
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Complete
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Definitions
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Literal
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Complete
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Definitions
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Literal
import Papers.WP.Proof.Spectral.RegularizedGeometricFunctional.Continuity
import Papers.WP.Proof.Spectral.RegularizedGeometricFunctional.Definitions
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualPositiveHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalFullSpectralLaw
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalGeometricMellin
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSourceL1Laws
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantComplexSelbergSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantFixedSmallTime
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantGeometric
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantGeometricLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantIntegralMeasurable
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantLimitIntegral
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbitalMellinSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbitalPositivity
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantPantsMean
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeWindow
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantWholeIntegral
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.FullOrbitalMellin
import Papers.WP.Proof.Spectral.RegularizedHeatSource.FullWpHeatL1
import Papers.WP.Proof.Spectral.RegularizedHeatSource.GeometricMellinDerivative
import Papers.WP.Proof.Spectral.RegularizedHeatSource.HeatDeterminesSignedRadon
import Papers.WP.Proof.Spectral.RegularizedHeatSource.LimitHeatAnalytic
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTime
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTimeMean
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiEvaluation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergComplexEulerProduct
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergRealEulerProduct
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonHeatLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbitalTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.UniformLargeTimeVariation
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ActualCore
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.FullTail
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.OrientedCatalogue
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.OrientedRadius
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.IntrinsicJordanHeat
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.RevisedPoleOrder
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusClassical
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusPrimitiveDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.GraphArithmetic
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.GraphArithmeticDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.GraphSpectral
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.GraphSpectralDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.PlaneDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.ScalarDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.SimpleWaistDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Fixed windows, spectral measures and determinants" =>

# v5: Fixed windows, spectral measures and determinants

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:eq:fixed-energy-measure" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.fixedEnergyModelMeasure, WP.V5.Stage1.FixedEnergy.fixedEnergyModelMeasure_apply, WP.V5.Stage1.FixedEnergy.fixedEnergyModelMeasure_regular") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "95", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-measure", citation := "19.1 — The sublinear limiting waist and energy measures", text := some { path := "source/arxiv-v5/14i-fixed-energy-spectrum.tex", startLine := 29, endLine := 32 } }] }
%%%

*19.1 — The sublinear limiting waist and energy measures.*

On $`[0,\infty)`, $`\mu_*(ds)=\sinh(s/2)\,ds/(8\pi^2)` and $`\nu_*=\beta_*\mu_*`, where $`\beta(s)` is the funnel ground-state energy. The pushforward is locally finite on $`[0,1/4)` and has no atom at zero.

*Parameters and scope.* g tends to infinity; sqrt(g)<<n<<g; d\_g=n^2/g tends to infinity X sampled from normalized WP law; all eigenvalues counted with multiplicity including residual modes Each test is continuous and compactly supported in \[0,1/4)

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The measure of (19.1) is the explicit scalar model-energy pushforward into \[0,1/4), with the printed waist factor, local finiteness and absence of atoms.
:::

:::proof "v5:eq:fixed-energy-measure" (uses := "v5:claim:funnel-model-spectrum, v5:lem:funnel-long-waist")

Use the long-waist lemma for compact inverse-energy sets and the behavior of beta at zero.

:::

:::theorem "v5:thm:fixed-energy-spectrum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.canonical_fixed_energy_compact_L1, WP.V5.Stage1.FixedEnergy.joint_canonical_fixed_energy_compact_L1") (uses := "v5:def:low-spectrum, v5:def:vague-convergence, v5:def:wp-random-surface, v5:eq:fixed-energy-measure")
%%%
source := { document := "paper-v5", spans := #[{ page := "95", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:fixed-energy-spectrum", citation := "19.1 — Fixed-energy spectral density", text := some { path := "source/arxiv-v5/14i-fixed-energy-spectrum.tex", startLine := 36, endLine := 47 } }] }
%%%

*19.1 — Fixed-energy spectral density.*

If $`g\to\infty` and $`\sqrt g\ll n\ll g`, put $`d_g=n^2/g`. For every $`\varphi\in C_c([0,1/4))`, $`\mathbb E|d_g^{-1}\sum_{0<\lambda_j(X)<1/4}\varphi(\lambda_j(X))-\int\varphi\,d\nu_*|\to0`. Both vague convergence in probability and vague convergence of mean measures follow; multiplicities and residual modes are included.

*Parameters and scope.* g tends to infinity; sqrt(g)<<n<<g; d\_g=n^2/g tends to infinity X sampled from normalized WP law; all eigenvalues counted with multiplicity including residual modes Each test is continuous and compactly supported in \[0,1/4)

*Formalization boundary.* On the canonical WP source the normalized positive spectrum converges on compact tests in mean absolute error, in expectation and in probability throughout the stated growth range.
:::

:::proof "v5:thm:fixed-energy-spectrum" (uses := "v5:eq:fixed-energy-L1")

Match the independently computed spectral mean with concentrated isolated funnel trial states, then approximate continuous tests.

:::

:::proposition "v5:eq:fixed-energy-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.canonical_fixed_energy_compact_L1, WP.V5.Stage1.FixedEnergy.joint_canonical_fixed_energy_compact_L1")
%%%
source := { document := "paper-v5", spans := #[{ page := "95", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-L1", citation := "19.2 — Sublinear fixed-energy convergence in mean absolute error", text := some { path := "source/arxiv-v5/14i-fixed-energy-spectrum.tex", startLine := 39, endLine := 43 } }] }
%%%

*19.2 — Sublinear fixed-energy convergence in mean absolute error.*

Under $`\sqrt g\ll n\ll g`, the formula (19.2) holds for each continuous compact test on $`[0,1/4)` with normalization $`d_g=n^2/g`.

*Parameters and scope.* g tends to infinity; sqrt(g)<<n<<g; d\_g=n^2/g tends to infinity X sampled from normalized WP law; all eigenvalues counted with multiplicity including residual modes Each test is continuous and compactly supported in \[0,1/4)

*Formalization boundary.* With the original normalization n squared over g, every compactly supported continuous test has vanishing expected absolute error against the explicit model measure.
:::

:::proof "v5:eq:fixed-energy-L1" (uses := "v5:eq:fixed-energy-count-bound, v5:eq:fixed-energy-count-matching, v5:eq:fixed-energy-pants-LLN")

Use the pants law of large numbers and mean/count matching, then continuous approximation.

:::

:::theorem "v5:thm:positive-density-spectrum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.AmbientPositive.actual_positive_density_with_characterization, WP.V5.Spectral.JointCompletion.actual_positive_cusp_spectra_and_uniform_low_tail, WP.V5.GenuineChildCut.actual_joint_positive_density_family_with_low_tail, WP.V5.GenuineChildCut.actual_positive_density_characterization, WP.V5.GenuineChildCut.actual_positive_density_unique, WP.V5.GenuineChildCut.actual_positive_density_all_approximations, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail, WP.V5.GenuineChildCut.actual_positive_density_L1") (uses := "v5:def:low-spectrum, v5:def:vague-convergence, v5:def:wp-random-surface, v5:eq:positive-orbital-functional, v5:eq:positive-spectral-characterization")
%%%
source := { document := "paper-v5", spans := #[{ page := "95", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:positive-density-spectrum", citation := "19.2 — Low spectrum at positive density", text := some { path := "source/arxiv-v5/14j-positive-density-spectrum.tex", startLine := 16, endLine := 32 } }] }
%%%

*19.2 — Low spectrum at positive density.*

There is a vaguely continuous family of Radon measures $`\nu_\lambda` on $`[0,1/4)`, $`0<\lambda<\infty`, such that for every $`g\to\infty`, $`n/g\to\lambda`, and $`\varphi\in C_c([0,1/4))`, $`\mathbb E|g^{-1}\sum_{0<\lambda_j(X)<1/4}\varphi(\lambda_j(X))-\int\varphi\,d\nu_\lambda|\to0`. Counts include residual modes and multiplicity. Each measure has no atom at zero and is uniquely determined by the planar functional and spectral characterization.

*Parameters and scope.* g tends to infinity; n/g tends to lambda in (0,infinity) Each energy test is in C\_c(\[0,1/4)); each length test H is even, smooth and compactly supported

*Formalization boundary.* The actual Laplacian determines one vaguely continuous family, including the zero endpoint for tests. The proof gives the orbital characterization, compact uniform convergence, no atom at zero and the closed threshold bound.
:::

:::proof "v5:thm:positive-density-spectrum" (uses := "v5:eq:positive-density-L1, v5:eq:positive-spectral-characterization, v5:prop:limiting-low-energy-mass")

First construct the spectral L1 limit without its zero-atom conclusion using fixed-degree positive trace and Riesz representation; use the independent finite-surface low-energy bound to exclude the atom.

:::

:::proposition "v5:eq:positive-density-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.AmbientPositive.actual_positive_density_continuous_CcL1, WP.V5.GenuineChildCut.actual_positive_density_L1, WP.V5.GenuineChildCut.actual_joint_positive_density_family_with_low_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "95", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-density-L1", citation := "19.3 — Positive-density spectral convergence without the no-atom addendum", text := some { path := "source/arxiv-v5/14j-positive-density-spectrum.tex", startLine := 21, endLine := 26 } }] }
%%%

*19.3 — Positive-density spectral convergence without the no-atom addendum.*

Whenever $`g\to\infty` and $`n/g\to\lambda\in(0,\infty)`, (19.3) holds for every $`\varphi\in C_c([0,1/4))`, including tests nonzero at zero. The measure is constructed by the multiplier characterization; this component does not assume absence of an atom.

*Parameters and scope.* g tends to infinity; n/g tends to lambda in (0,infinity) Each energy test is in C\_c(\[0,1/4)); each length test H is even, smooth and compactly supported

*Formalization boundary.* The normalized original operator integrals converge in mean absolute error for all compactly supported continuous tests on the half open energy interval.
:::

:::proof "v5:eq:positive-density-L1" (uses := "v5:eq:positive-local-count, v5:eq:positive-spectral-characterization, v5:eq:positive-transfer-error")

Fixed-Q orbital transfer, then Q to infinity, Riesz representation, and local expected-count approximation.

:::

:::proposition "v5:eq:positive-orbital-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.NonsimpleL2.original_nonsimple_centered_l2_from_physical_cut, WP.V5.NonsimpleL2.original_full_orbital_l1, WP.V5.Spectral.ActualPhysicalFamily.actual_orbital_l1_supplier, WP.V5.NonsimpleL2.wp_original_nonsimple_centered_l2_from_physical_cut, WP.V5.NonsimpleL2.wp_original_full_orbital_l1") (uses := "v5:def:wp-random-surface, v5:eq:positive-orbital-functional, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-orbital-L1", citation := "19.4 — Positive-density orbital concentration", text := some { path := "source/arxiv-v5/14j-positive-density-spectrum.tex", startLine := 51, endLine := 54 } }] }
%%%

*19.4 — Positive-density orbital concentration.*

For every fixed even $`H\in C_c^\infty(\mathbb R)`, as $`g\to\infty`, $`n/g\to\lambda\in(0,\infty)`, $`\mathbb E|g^{-1}\mathcal O_X(H)-\Omega_\lambda(H)|\to0`. The limiting functional is continuous on compact positive density intervals.

*Parameters and scope.* g tends to infinity; n/g tends to lambda in (0,infinity) Each energy test is in C\_c(\[0,1/4)); each length test H is even, smooth and compactly supported

*Formalization boundary.* The full primitive orbital statistic divided by genus converges in mean absolute deviation to the orbital functional for smooth compactly supported even tests. The smooth-source construction supplies the support and size bounds used by the theorem.
:::

:::proof "v5:eq:positive-orbital-L1" (uses := "v5:prop:positive-functional-finite-continuous, v5:prop:positive-nonsimple-second-moment, v5:prop:positive-short-waist-cutoff, v5:prop:positive-simple-truncated-moments")

Compute one/two distinguished-carrier moments, bound intersecting pairs, truncate short simple waists, and add the simple/nonsimple L1 conclusions.

:::

:::theorem "v5:thm:cusp-dominated-spectrum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.JointCompletion.actual_positive_cusp_spectra_and_uniform_low_tail, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail, WP.V5.GenuineChildCut.actual_cusp_all_approximations") (uses := "v5:def:cusp-endpoint-functional, v5:def:low-spectrum, v5:def:vague-convergence, v5:def:wp-random-surface, v5:thm:positive-density-spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:cusp-dominated-spectrum", citation := "19.3 — Universal cusp-dominated low spectrum", text := some { path := "source/arxiv-v5/14k-cusp-dominated-spectrum.tex", startLine := 17, endLine := 36 } }] }
%%%

*19.3 — Universal cusp-dominated low spectrum.*

There is a Radon measure $`\nu_\infty` on $`[0,1/4)` such that for every integer sequence $`g=g(n)\ge0` with $`g=o(n)` and $`n\to\infty`, (19.5) holds for every continuous compact test with normalization n, including multiplicities and residual eigenvalues. Moreover $`\lambda^{-1}\nu_\lambda\to\nu_\infty` vaguely as $`\lambda\to\infty`; its characterization is (V.8) with $`\Omega_\infty`, and it has no atom at zero.

*Parameters and scope.* n tends to infinity; g=g(n)>=0 integer and g=o(n), including fixed genus and zero Energy support is fixed below 1/4; lambda tends to infinity only for the separate continuity conclusion

*Formalization boundary.* On the actual WP family the joint theorem treats every genus negligible relative to the cusp count, including fixed genus zero. The unique limiting measure is also identified by the common orbital limit for every positive support radius and every admissible approximating sequence, with the fixed-degree genus limit taken first.
:::

:::proof "v5:thm:cusp-dominated-spectrum" (uses := "v5:eq:cusp-dominated-L1, v5:eq:cusp-dominated-continuity, v5:prop:limiting-low-energy-mass")

Use the cusp-dominated orbital law in the fixed-degree trace transfer; prove endpoint continuity uniformly in density and exclude zero by the finite-surface bound.

:::

:::proposition "v5:eq:cusp-dominated-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.AmbientMultiplicity.all_genus_full_multiplicity_measure, WP.V5.AmbientMultiplicity.all_genus_joint_source_operator_measure, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-dominated-L1", citation := "19.5 — The all-genus cusp-dominated spectral L1 law", text := some { path := "source/arxiv-v5/14k-cusp-dominated-spectrum.tex", startLine := 21, endLine := 25 } }] }
%%%

*19.5 — The all-genus cusp-dominated spectral L1 law.*

For $`n\to\infty`, $`g=g(n)\ge0`, $`g=o(n)`, and each $`\varphi\in C_c([0,1/4))`, $`\mathbb E|n^{-1}\sum_{0<\lambda_j(X)<1/4}\varphi(\lambda_j(X))-\int\varphi\,d\nu_\infty|\to0`.

*Parameters and scope.* n tends to infinity; g=g(n)>=0 integer and g=o(n), including fixed genus and zero Energy support is fixed below 1/4; lambda tends to infinity only for the separate continuity conclusion

*Formalization boundary.* The expectation is taken on the original WP moduli space. The normalization is by the cusp count, and the operator measure includes residual multiplicities.
:::

:::proof "v5:eq:cusp-dominated-L1" (uses := "v5:eq:cusp-dominated-transfer, v5:ext:riesz-representation")

Use the cusp orbital concentration and uniform trace transfer; construct the measure without assuming the no-atom addendum.

:::

:::proposition "v5:eq:cusp-dominated-continuity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.AmbientCuspEndpoint.actual_positive_to_cusp_vague_endpoint, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-dominated-continuity", citation := "19.6 — The positive-density measures approach the cusp endpoint", text := some { path := "source/arxiv-v5/14k-cusp-dominated-spectrum.tex", startLine := 28, endLine := 31 } }] }
%%%

*19.6 — The positive-density measures approach the cusp endpoint.*

$`\lambda^{-1}\nu_\lambda\to\nu_\infty` vaguely on $`[0,1/4)` as $`\lambda\to\infty`.

*Parameters and scope.* n tends to infinity; g=g(n)>=0 integer and g=o(n), including fixed genus and zero Energy support is fixed below 1/4; lambda tends to infinity only for the separate continuity conclusion

*Formalization boundary.* Scaling the same finite-density measure by the reciprocal of the density gives the cusp limit in the vague topology.

Background links: {bpref "v5:eq:cusp-dominated-transfer"}[v5:eq:cusp-dominated-transfer]; {bpref "v5:eq:positive-transfer-error"}[v5:eq:positive-transfer-error].
:::

:::proof "v5:eq:cusp-dominated-continuity" (uses := "v5:eq:cusp-dominated-functional, v5:prop:cusp-diverging-genus-orbital-law, v5:rev:lem:huang-deterministic, v5:rev:lem:huang-retained-mass, v5:rev:lem:huang-trace")

The fixed-Q trace error is uniform for lambda bounded below, so first take the endpoint functional limit, then Q to infinity.

:::

:::definition "v5:def:cusp-endpoint-functional" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional, WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional_eq_source, WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional_cutoff_independent, WP.V5.Stage1.OrbitalEndpoint.critical_boundary_factor") (uses := "v5:eq:boundary-endpoints, v5:eq:positive-cap-series, v5:eq:positive-orbital-functional")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The endpoint planar orbital functional", text := some { path := "source/arxiv-v5/14k-cusp-dominated-spectrum.tex", startLine := 38, endLine := 48 } }] }
%%%

*The endpoint planar orbital functional.*

Define $`\Omega_\infty` by dividing the planar formula (T.2) by lambda and replacing $`x,Y,K_x,\mathfrak b_Y` by $`x_c,y_0,K_{x_c},I_0(j_{0,1}L/(2\pi))`.

*Parameters and scope.* n tends to infinity; g=g(n)>=0 integer and g=o(n), including fixed genus and zero Energy support is fixed below 1/4; lambda tends to infinity only for the separate continuity conclusion

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Both terms of the original cusp-endpoint functional are present, with x\_c, y\_0, their literal Bessel boundary profile and cap series. The nonsimple term uses the original normalized WP filling integral with the real fixed-length bordered family explicit. The support cutoff is independent. All four formula roots audit to standard axioms.
:::

:::proof "v5:def:cusp-endpoint-functional" (uses := "v5:ext:fixed-genus")

Definition; the critical cap series converges by its j^(-5/2) tail.

:::

:::proposition "v5:eq:cusp-dominated-functional" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional, WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional_eq_source, WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional_cutoff_independent, WP.V5.Stage1.OrbitalEndpoint.cusp_dominated_functional_smooth_source, WP.V5.GenuineChildCut.actual_cusp_orbital_limits, WP.V5.Stage1.OrbitalEndpoint.joint_criticalOrbitalFunctional_eq_source, WP.V5.Stage1.OrbitalEndpoint.joint_criticalOrbitalFunctional_cutoff_independent, WP.V5.Stage1.OrbitalEndpoint.joint_cusp_dominated_functional_smooth_source") (uses := "v5:def:cusp-endpoint-functional")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-dominated-functional", citation := "19.7 — The critical orbital functional limit", text := some { path := "source/arxiv-v5/14k-cusp-dominated-spectrum.tex", startLine := 50, endLine := 53 } }] }
%%%

*19.7 — The critical orbital functional limit.*

For every fixed even compact smooth H, $`\lambda^{-1}\Omega_\lambda(H)\to\Omega_\infty(H)` as lambda tends to infinity.

*Parameters and scope.* n tends to infinity; g=g(n)>=0 integer and g=o(n), including fixed genus and zero Energy support is fixed below 1/4; lambda tends to infinity only for the separate continuity conclusion

*Formalization boundary.* The same marked boundary family gives both critical integrals, cutoff independence and the limit after division by lambda for every even smooth compactly supported test. The bordered slices supply the native nonsimple fibres.
:::

:::proof "v5:eq:cusp-dominated-functional" (uses := "v5:eq:boundary-endpoints, v5:eq:positive-cap-series, v5:ext:fixed-genus, v5:prop:positive-functional-finite-continuous")

Use critical-weight summability of the planar caps, bounded boundary profiles and the fixed-support fiber bounds.

:::

:::proposition "v5:eq:cusp-dominated-orbital-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.DenseSimple.original_full_simple_endpoint_waist_l1, WP.V5.DenseFullL1.original_cusp_diverging_genus_orbital_law, WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1, WP.V5.GenuineChildCut.actual_cusp_orbital_limits, WP.V5.CuspComplete.joint_simple_waist_l1, WP.V5.CuspComplete.joint_diverging_orbital_l1, WP.V5.CuspComplete.joint_all_genus_orbital_l1, WP.V5.CuspComplete.joint_waist_removal") (uses := "v5:def:cusp-endpoint-functional, v5:def:wp-random-surface, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "96", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-dominated-orbital-L1", citation := "19.8 — The all-genus cusp-dominated orbital L1 law", text := some { path := "source/arxiv-v5/14k-cusp-dominated-spectrum.tex", startLine := 66, endLine := 69 } }] }
%%%

*19.8 — The all-genus cusp-dominated orbital L1 law.*

For every fixed even compact smooth H and every integer sequence $`g=o(n)`, including $`g=0`, $`\mathbb E|n^{-1}\mathcal O_X(H)-\Omega_\infty(H)|\to0` as n tends to infinity.

*Parameters and scope.* n tends to infinity; g=g(n)>=0 integer and g=o(n), including fixed genus and zero Energy support is fixed below 1/4; lambda tends to infinity only for the separate continuity conclusion

*Formalization boundary.* The full orbital L1 limit applies to every sequence with n tending to infinity and g/n tending to zero. Its proof includes the simple waist bound and a uniform all-genus short-waist estimate, without imposing genus divergence.
:::

:::proof "v5:eq:cusp-dominated-orbital-L1" (uses := "v5:prop:cusp-diverging-genus-orbital-law, v5:prop:cusp-fixed-positive-genus-orbital-law, v5:prop:cusp-sphere-orbital-law")

Prove the same limiting moments for diverging, fixed positive and zero genus, then use the subsequence principle.

:::

:::definition "v5:eq:regularized-measure" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.ActualSignedRadon.actualContinuousDensity_complex, WP.V5.Stage1.RegularizedHeat.ActualSignedRadon.actualThreshold_complex, WP.V5.Stage1.RegularizedHeat.SignedIntegrals.actualNNReal_compact_source_integrable, WP.V5.Stage1.RegularizedHeat.SignedIntegrals.exists_unique_actual_compact_functional, WP.V5.Stage1.RegularizedHeat.SignedIntegrals.exists_actual_compact_oriented_heat_pair, WP.Probability.LocallyFiniteSignedRadonMeasure.pairing_ext, WP.V5.Stage1.RegularizedHeat.WeightedJordan.uniform_actual_intrinsic_jordan_heat_v12, WP.V5.Stage1.RegularizedHeat.ScatteringPhase.phase_deriv, WP.V5.Stage1.RegularizedHeat.ScatteringPhase.determinant_eq_phase") (uses := "v5:def:low-spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "97", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-measure", citation := "19.9 — The width-one geometrically regularized signed spectral measure", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 23, endLine := 31 } }] }
%%%

*19.9 — The width-one geometrically regularized signed spectral measure.*

For $`F\in C_c([0,\infty))`, define $`\mathfrak m_X(F)` by (19.9): all discrete L2 eigenvalues (zero and embedded included), the negative scattering logarithmic derivative, the n/(2pi) digamma-plus-log2 integral, and threshold correction $`-(n-\operatorname{tr}\Phi_X(1/2))F(1/4)/4`. This is a signed locally finite measure.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The original UNNORMALIZED (19.9) is represented on NNReal by a quotient of actual pairs of positive locally finite Radon measures under equality on real compact continuous tests. Its pairing contains all discrete L2 eigenvalues including zero and embedded modes, the complex-s derivative scattering term with coefficient -1/(4pi), n/(2pi) times Re digamma+log2 and the exact -(n-tr Phi(1/2))/4 quarter-energy atom. Reality and separate absolute integrability of the two frequency integrals are proved. The literal NNReal-to-real coercion pushforward is proved; no compact real extension is assumed. This functional Radon-difference model is not claimed to be a globally finite SignedMeasure or an implemented conventional local-Borel Jordan/Riesz equivalence. The same actual free discrete cofinite SL(2,R) quotient, closed differential graph, width-one cusp atlas and identified actual Eisenstein family are retained. Graph single-valuedness and EisensteinIdentification are explicit classical realization premises, not a constructed common spectral realization. The only ordinary inputs in the complete TYPE/VALUE closure are the already reviewed actual Selberg heat identity, positive-cusp critical scattering theorem and actual Laplacian nonnegativity. No new paper estimate, arbitrary trace function or desired-result field is assumed.  Existence and uniqueness of the signed functional are now proved in public theorem types that bind the measure and representative before ALL tests/times. The exact actualNNRealSigned/Pair are the proof witnesses. Classical local-finiteness proof payloads are thus kept in the proof, with no unproved premise or actual object replaced; the unchanged strict collector rejects proof-payload-dependent types. The initial rejected association attempt is retained as evidence. The SAME signed source now has a unique mutually singular local Radon Jordan pair. Both Jordan parts have every positive-real-part complex heat test L1, and their difference equals the full original spectral heat and full oriented orbital formula. The former representative-specific and unimplemented-local-Jordan limitations are superseded by this actual construction; no globally finite SignedMeasure or common spectral realization is claimed.
:::

:::proof "v5:eq:regularized-measure"

Definition in width-one cusp coordinates with unshifted Laplacian; the derivative of phi is with respect to complex s.

:::

:::definition "v5:eq:regularized-heat-functions" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geodesicHeatKernel, WP.Task2.CoefficientsWindows.hyperbolicPlaneHeatDensity, WP.V5.Stage1.RegularizedGeometric.geometricFunctional, WP.V5.Stage1.RegularizedGeometric.geometricFunctional_smooth_source, WP.V5.Stage1.RegularizedHeat.wpHeatCutoffValue") (uses := "v5:def:cusp-endpoint-functional, v5:eq:positive-orbital-functional")
%%%
source := { document := "paper-v5", spans := #[{ page := "97", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-heat-functions", citation := "19.10 — The complex heat kernels and density-parametrized orbital family", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 42, endLine := 48 } }] }
%%%

*19.10 — The complex heat kernels and density-parametrized orbital family.*

For $`\operatorname{Re}z>0`, $`G_z(u)=e^{-z/4-u^2/(4z)}/\sqrt{4\pi z}` and $`k_{\mathbb H}(z)=(4\pi)^{-1}\int_{\mathbb R}e^{-z(1/4+r^2)}r\tanh(\pi r)dr`. Define $`\mathcal G_\theta=\theta\Omega_{1/\theta}` for theta>0 and $`\mathcal G_0=\Omega_\infty`; the square root is positive at real positive times.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The original kernels and theta-orbital functionals use their exact signed normalization, including theta=0. The complex orbital extension uses the same real functionals and the original repetition-length cutoffs.
:::

:::proof "v5:eq:regularized-heat-functions"

Definition, initially on fixed even compact smooth length tests; extension to heat kernels is proved separately.

:::

:::theorem "v5:thm:regularized-spectrum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_full_regularized_spectral_law, WP.V5.Stage1.RegularizedHeat.joint_canonical_full_regularized_spectral_law") (uses := "v5:def:vague-convergence, v5:def:wp-random-surface, v5:eq:regularized-heat-functions, v5:eq:regularized-measure, v5:thm:cusp-dominated-spectrum, v5:thm:positive-density-spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "97", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:regularized-spectrum", citation := "19.4 — Full regularized spectral law", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 54, endLine := 79 } }] }
%%%

*19.4 — Full regularized spectral law.*

There is a vaguely continuous family of signed Radon measures $`\mathfrak m_\theta` on \[0,infinity), theta>=0. If n tends to infinity and g/n tends to theta, every compact continuous energy test has mean absolute n-normalized error tending to zero. Its heat transform is $`\mathcal R_\theta(z)=2\pi(1+2\theta)k_{\mathbb H}(z)+\mathcal G_\theta(G_z)` for Re z>0. Every fixed derivative converges in expected sup norm on compact time sets. Below 1/4 the measure equals $`\theta\nu_{1/\theta}` for theta>0 and $`\nu_\infty` at zero; it has no atom at zero.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The canonical joint law gives the continuous signed family, the characterized low energy and cusp laws, and the heat identity. Every compact test and every derivative order on compact subsets of the right half-plane has the claimed mean convergence.
:::

:::proof "v5:thm:regularized-spectrum" (uses := "v5:eq:cusp-dominated-L1, v5:eq:positive-density-L1, v5:eq:regularized-L1, v5:eq:regularized-analytic-L1, v5:eq:regularized-limit-heat, v5:prop:limiting-low-energy-mass")

Prove a deterministic repetition tail, obtain holomorphic heat convergence, bound negative scattering mass and signed total variation, then reconstruct continuous tests by compactified heat moments.

:::

:::proposition "v5:eq:regularized-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_wp_exists_unique_signed_radon_limit, WP.V5.Stage1.RegularizedHeat.actual_wp_signed_limit_representative, WP.V5.Stage1.RegularizedHeat.canonical_wp_compact_signed_expectation_tendsto, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_exists_unique_signed_radon_limit, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_signed_limit_representative, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_compact_signed_expectation_tendsto")
%%%
source := { document := "paper-v5", spans := #[{ page := "97", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-L1", citation := "19.11 — The signed full-energy compact-test L1 law", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 59, endLine := 63 } }] }
%%%

*19.11 — The signed full-energy compact-test L1 law.*

If $`n\to\infty`, $`g/n\to\theta\in[0,\infty)`, then for every $`F\in C_c([0,\infty))`, $`\mathbb E|\mathfrak m_X(F)/n-\mathfrak m_\theta(F)|\to0`.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The common identified Eisenstein family gives a unique locally finite signed Radon limit. For every compact test the normalized pairing converges in mean absolute error, with the canonical expectation limit.
:::

:::proof "v5:eq:regularized-L1" (uses := "v5:prop:regularized-signed-measure-construction")

Use the independent signed heat-moment construction and total variation bound.

:::

:::proposition "v5:eq:regularized-limit-heat" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_signed_radon_limit_heat_transform, WP.V5.Stage1.RegularizedHeat.signed_radon_eq_of_heat_transform, WP.V5.Stage1.RegularizedHeat.canonical_wp_exists_unique_signed_radon_limit, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_signed_radon_limit_heat_transform, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_exists_unique_signed_radon_limit")
%%%
source := { document := "paper-v5", spans := #[{ page := "97", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-limit-heat", citation := "19.12 — The limiting full-energy heat transform", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 65, endLine := 69 } }] }
%%%

*19.12 — The limiting full-energy heat transform.*

For Re z>0, $`\int_0^\infty e^{-zE}d\mathfrak m_\theta(E)=2\pi(1+2\theta)k_{\mathbb H}(z)+\mathcal G_\theta(G_z)`.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The signed measure has the claimed complex heat transform with both signs integrable. The original uniqueness theorem uses the complete heat transform.
:::

:::proof "v5:eq:regularized-limit-heat" (uses := "v5:prop:regularized-heat-convergence, v5:prop:regularized-signed-measure-construction")

First construct the orbital heat limit independently; identify its representing signed measure by polynomial heat moments.

:::

:::proposition "v5:eq:regularized-analytic-L1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_wp_regularized_heat_derivative_compact_L1, WP.V5.Stage1.RegularizedHeat.wp_regularized_heat_limit_analyticOnNhd, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_regularized_heat_derivative_compact_L1, WP.V5.Stage1.RegularizedHeat.joint_wp_regularized_heat_limit_analyticOnNhd")
%%%
source := { document := "paper-v5", spans := #[{ page := "97", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-analytic-L1", citation := "19.13 — Local uniform complex heat convergence with derivatives", text := some { path := "source/arxiv-v5/14l-regularized-spectrum.tex", startLine := 71, endLine := 74 } }] }
%%%

*19.13 — Local uniform complex heat convergence with derivatives.*

For every compact $`K\subset\{\operatorname{Re}z>0\}` and fixed integer q>=0, $`\mathbb E\sup_{z\in K}|n^{-1}\mathcal R_X^{(q)}(z)-\mathcal R_\theta^{(q)}(z)|\to0`.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) Complex time z has positive real part; K is any fixed compact subset and q>=0 is a fixed derivative order Energy tests are in C\_c(\[0,infinity)); width-one cusp coordinates fix the scattering normalization

*Formalization boundary.* The heat limit is analytic throughout the right half-plane. Each derivative converges in mean for the supremum over the whole compact set.
:::

:::proof "v5:eq:regularized-analytic-L1" (uses := "v5:prop:regularized-heat-convergence")

Cauchy formulas on surrounding contours, using the orbital tail and a common integrable compact-support test.

:::

:::definition "v5:eq:determinant-orbital-limit" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.wp_orbital_heat_limit_integral_properties, WP.V5.Stage1.RegularizedHeat.actual_wp_real_orbital_heat_limit_L1") (uses := "v5:def:surface-area, v5:eq:regularized-heat-functions, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "98", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:determinant-orbital-limit", citation := "19.15 — The limiting orbital heat integral", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 32, endLine := 36 } }] }
%%%

*19.15 — The limiting orbital heat integral.*

Define $`\mathcal B_X(t)=\mathcal O_X(G_t)`, $`\mathcal B_\theta(t)=\mathcal G_\theta(G_t)` and $`I_\theta=\int_0^\infty\mathcal B_\theta(t)dt/t`, with $`A_X=\operatorname{area}(X)` and $`a_\theta=2\pi(1+2\theta)`.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The original uncut real orbital heat converges on the same WP law. The limiting orbital integral of (19.15) is finite, strictly positive, and continuous over the entire nonnegative density range.
:::

:::proof "v5:eq:determinant-orbital-limit"

Definition; existence, finiteness, continuity and positivity are separate conclusions.

:::

:::definition "v5:def:oriented-selberg-product" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actualOrientedSelbergEuler, WP.V5.Stage1.RegularizedHeat.actual_oriented_selberg_euler_complex, WP.V5.Stage1.RegularizedHeat.actual_oriented_selberg_euler_ofReal") (uses := "v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "98", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The paper Selberg product convention", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 37, endLine := 56 } }] }
%%%

*The paper Selberg product convention.*

$`Z_X(s)=\prod_{\gamma\ \mathrm{primitive\ oriented}}\prod_{j\ge0}(1-e^{-(s+j)\ell_\gamma})` for Re s>1. Both orientations appear as distinct primitive covering-group conjugacy classes.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The actual complex Euler product on Re(s)>1 uses all oriented primitive classes and every j ≥ 0. Its nonzero convergent product and holomorphic function, with the exact real restriction, use standard axioms.
:::

:::proof "v5:def:oriented-selberg-product"

Definition and explicit orientation convention; it is matched to the orbital heat sum, and must not silently be switched to a square-root convention.

:::

:::definition "v5:eq:geometric-determinant-definition" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_wp_geometric_mellin_initial, WP.V5.Stage1.RegularizedHeat.canonical_wp_geometric_mellin_continuation, WP.V5.Stage1.RegularizedHeat.canonicalWpGeometricMellinIntegral, WP.V5.Stage1.RegularizedHeat.actualWpGeometricLogDeterminant") (uses := "v5:eq:regularized-measure")
%%%
source := { document := "paper-v5", spans := #[{ page := "99", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:geometric-determinant-definition", citation := "19.16 — The geometrically regularized Mellin determinant", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 58, endLine := 64 } }] }
%%%

*19.16 — The geometrically regularized Mellin determinant.*

$`\zeta_X^{\rm geom}(w)=\Gamma(w)^{-1}\int_0^\infty t^{w-1}(\mathcal R_X(t)-1)dt` initially for Re w>1, and $`\log\det{}'_{\rm geom}\Delta_X=-(\zeta_X^{\rm geom})'(0)` after continuation.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The literal geometric Mellin (19.16) on the original regularized heat continues on the punctured plane using the completely verified scalar plane term and the native entire orbital Mellin. The currently registered original spectral heat realization still contributes the inherited mathematical dependencies.
:::

:::proof "v5:eq:geometric-determinant-definition"

Definition with the zero mode subtracted before integration; the exact continuation is proved in the determinant identity.

:::

:::definition "v5:def:hyperbolic-plane-determinant-density" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.hyperbolicPlaneDeterminantDensity") (uses := "v5:eq:regularized-heat-functions")
%%%
source := { document := "paper-v5", spans := #[{ page := "99", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The hyperbolic-plane determinant density", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 65, endLine := 72 } }] }
%%%

*The hyperbolic-plane determinant density.*

$`E_{\mathbb H}=(4\zeta_{\rm R}'(-1)-1/2+\log(2\pi))/(4\pi)`.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:def:hyperbolic-plane-determinant-density"

Definition of the constant; its identification as a Mellin derivative is the cited classical input.

:::

:::corollary "v5:cor:cusp-density-determinant" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_cusp_density_determinant, WP.V5.Stage1.RegularizedHeat.actual_wp_geometric_log_determinant_eq, WP.V5.Stage1.RegularizedHeat.hyperbolic_plane_mellin_density_proved, WP.V5.Stage1.RegularizedHeat.actual_wp_selberg_complex_continuation, WP.V5.Stage1.RegularizedHeat.canonical_wp_geometric_mellin_continuation, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_cusp_density_determinant, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_geometric_log_determinant_eq, WP.V5.Stage1.RegularizedHeat.joint_hyperbolic_plane_mellin_density_proved, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_selberg_complex_continuation, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_geometric_mellin_continuation") (uses := "v5:def:hyperbolic-plane-determinant-density, v5:def:oriented-selberg-product, v5:eq:determinant-orbital-limit, v5:eq:geometric-determinant-definition")
%%%
source := { document := "paper-v5", spans := #[{ page := "99", pdf := some { path := "source/paper-v5.pdf" }, anchor := "cor:cusp-density-determinant", citation := "19.5 — Log determinants at positive cusp density", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 74, endLine := 88 } }] }
%%%

*19.5 — Log determinants at positive cusp density.*

$`I_\theta` is finite, strictly positive and continuous for $`0\le\theta<\infty`. If $`n\to\infty` and $`g/n\to\theta`, then $`\mathbb E|n^{-1}\log Z_X'(1)+I_\theta|\to0` and $`\mathbb E|A_X^{-1}\log\det{}'_{\rm geom}\Delta_X-(E_{\mathbb H}-I_\theta/a_\theta)|\to0`. The second limiting value is strictly below E\_H.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* For the same continuous positive orbital integral both normalized logarithms converge in mean throughout the full density range. The limit of the area-normalized geometric determinant is strictly below the plane density.
:::

:::proof "v5:cor:cusp-density-determinant" (uses := "v5:eq:cusp-density-determinant-law, v5:prop:determinant-integral-limit, v5:prop:determinant-orbital-strict-positivity")

Use compact-time regularized heat convergence with averaged endpoint tails, the exact Selberg/Mellin normalization and strict positivity from short two-cusp pants.

:::

:::proposition "v5:eq:cusp-density-determinant-law" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_selberg_log_derivative_L1, WP.V5.Stage1.RegularizedHeat.actual_wp_geometric_log_determinant_L1, WP.V5.Stage1.RegularizedHeat.actual_wp_geometric_log_determinant_eq, WP.V5.Stage1.RegularizedHeat.actual_wp_selberg_complex_continuation, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_selberg_log_derivative_L1, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_geometric_log_determinant_L1, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_geometric_log_determinant_eq, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_selberg_complex_continuation")
%%%
source := { document := "paper-v5", spans := #[{ page := "99", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-density-determinant-law", citation := "19.17 — The Selberg and geometric log-determinant L1 limits", text := some { path := "source/arxiv-v5/14n-spectral-determinant.tex", startLine := 80, endLine := 86 } }] }
%%%

*19.17 — The Selberg and geometric log-determinant L1 limits.*

The two limits (19.17) hold simultaneously for every sequence n->infinity, g/n->theta in \[0,infinity), with the precise geometric regularization (19.16) and oriented Selberg product.

*Parameters and scope.* n tends to infinity; g/n tends to theta in \[0,infinity) A\_X=area(X), a\_theta=2pi(1+2theta), t>0 Selberg primitives are oriented; the geometric Mellin integral initially has Re w>1

*Formalization boundary.* The Selberg logarithm divided by the cusp count and the geometric logarithm divided by area both converge in mean absolute error with the stated signs and area factor.
:::

:::proof "v5:eq:cusp-density-determinant-law" (uses := "v5:eq:selberg-derivative-heat, v5:ext:gauss-bonnet, v5:prop:determinant-integral-limit, v5:prop:geometric-selberg-determinant-identity")

Combine J\_X/n->I\_theta with log Zprime=gamma\_E-J\_X, then divide the exact geometric determinant identity by area and use A\_X/n->a\_theta.

:::

:::definition "v5:eq:positive-cap-series" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.planarCapSeries, WP.Task2.CoefficientsWindows.planar_cap_series_properties, WP.Task2.CoefficientsWindows.planar_cap_series_uniform") (uses := "v5:def:wp-volume, v5:eq:H8")
%%%
source := { document := "paper-v5", spans := #[{ page := "227", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-cap-series", citation := "T.1 — The convergent planar cap series", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 40, endLine := 43 } }] }
%%%

*T.1 — The convergent planar cap series.*

For $`P=2\pi^2` and $`0<x<x_c`, define $`K_x(L)=\sum_{a\ge2}P^{-(a-2)}V_{0,a+1}(0^a,L)x^a/a!`. It satisfies $`K_x(0)=\Phi_0'(x)` and $`K_x(L)\le e^{L/2}\Phi_0'(x)`, with analyticity uniform on bounded length and compact subcritical x intervals.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original coefficient, saddle, tilted law and planar-cap series definitions, exact endpoints and quantifier order are retained. Full analytic, calibration, moment, rate and series producers are checked in audit/v5/coefficient-volume-complete. Where present, the original numerical P, IntersectionRealization and WP geometry specifications remain explicit. Only existing one-point nef and GIKM inputs occur in the proved closures; no new classical or desired-result premise is introduced, and no concrete DM/WP realization is constructed.
:::

:::proof "v5:eq:positive-cap-series" (uses := "v5:ext:boundary-volume-majorant, v5:ext:fixed-genus, v5:ext:hide-thomas-bounded-boundaries")

Use nonnegative boundary polynomials and the exponential boundary-volume majorant.

:::

:::definition "v5:def:positive-simple-waist-weight" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.simpleWaistWeight") (uses := "v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "227", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The simple-waist weight with both orientations", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 50, endLine := 54 } }] }
%%%

*The simple-waist weight with both orientations.*

For even compact smooth H define $`J_H(L)=\sum_{r\ge1}LH(rL)/\sinh(rL/2)`; both orientations of a single unoriented simple waist are included.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:def:positive-simple-waist-weight"

Definition; the factor two must remain compatible with the oriented orbital statistic.

:::

:::definition "v5:def:normalized-carrier" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.DisjointCarriers.canonicalCarrierInterior, WP.V5.Stage1.DisjointCarriers.canonicalCarrierBoundaryCatalogue, WP.V5.Stage1.DisjointCarriers.canonicalCarrierBoundaryCatalogue_mem, WP.V5.Stage1.NonsimpleArea.original_normalized_carrier_on_actual_cut_canonical") (uses := "v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "227", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Huang normalized carriers with repeated boundary slots", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 55, endLine := 66 } }] }
%%%

*Huang normalized carriers with repeated boundary slots.*

A normalized carrier of a nonsimple primitive geodesic is obtained by filling disk complementary pieces, completing peripheral punctured disks to cusps, and tightening boundary curves. Two boundaries tightening to one ambient geodesic remain distinct slots. Its type is $`(h_0,a_0,k)`, complexity $`m=2h_0+a_0+k-2\ge1`; its interior injects by a local isometry and the curve fills it.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The original normalized interior equals the projected closed geodesic hull of the same ambient trace component. An original primitive is in its finite boundary catalogue exactly when its entire trace is in the physical frontier. The original cusp, cut half-side and complexity readout remains present. The normalized carrier on the original marked cut uses its source-derived coherent lift. Its public type has a standard-only axiom closure and the proof retains nine registered dependencies.
:::

:::proof "v5:def:normalized-carrier"

This is the cited geometric definition, including seam slots and the filling complement.

:::

:::definition "v5:def:positive-orbital-fiber" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.NonsimpleFunctional.original_rawFibre_native_chart, WP.V5.Stage1.NonsimpleFunctional.original_positive_planar_fibre, WP.V5.Stage1.NonsimpleFunctional.rawFibre, WP.V5.Stage1.NonsimpleFunctional.normalizedFibre, WP.V5.Stage1.NonsimpleFunctional.rawFibre_eq_volume_mul_average, WP.V5.CutOrbitalIntegration.component_value_is_actual_orbital_canonical, WP.V5.Spectral.TypedCarrier.actual_typed_shape_wp_lintegral_canonical, WP.V5.Spectral.TypedCarrier.original_wp_fixed_carrier_integral_J15_canonical, WP.V5.Stage1.NonsimpleArea.original_normalized_carrier_on_actual_cut_canonical") (uses := "v5:def:normalized-carrier, v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The every-fiber WP orbital integrals", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 67, endLine := 82 } }] }
%%%

*The every-fiber WP orbital integrals.*

For a planar carrier with a inherited cusps and k labeled positive slots, $`I_H^{0,a,k}(\mathbf L)=\int_{\mathcal M_{0,a+k}(0^a,\mathbf L)}A_H(Y)\,d\mathrm{WP}`, with $`A_H=\sum_{\alpha\ \mathrm{oriented\ primitive\ filling}}\sum_{\nu\ge1}\ell_\alpha H(\nu\ell_\alpha)/(2\sinh(\nu\ell_\alpha/2))`. Set $`\widehat I_H^{a,k}=P^{-(a+k-3)}I_H^{0,a,k}`. Numerator and volume denominator use the same orbifold WP measure.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. At every positive labelled length the actual signed fibre statistic is integrated over the original fixed-length WP orbifold measure. The native chart pullback is measure preserving, all filling primitives and positive repetitions remain literal, and the normalized power and same-measure WP average are exact. The actual normalized carrier is on the original marked cut. The exact component observable agrees with the intrinsic physical filling statistic and the actual fixed-type integration reads that value on the same marked source. The remaining ordinary WP, core, and chart realizations are identified by the listed inputs. The same source-derived lift gives a public marked-cut carrier type with standard-only axioms and the original marked lengths and labels. The canonical readout uses the coherent lift of the original WP source. The public types preserve the exact marked data and original WP integral and have standard-only type axiom closures.
:::

:::proof "v5:def:positive-orbital-fiber" (uses := "v5:ext:huang-every-fiber-integration")

Define actual Borel fiber functions, not an arbitrary a.e. disintegration.

:::

:::definition "v5:eq:positive-orbital-functional" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.PositiveFunctional.orbitalFunctional, WP.V5.Stage1.PositiveFunctional.orbitalFunctional_eq_source, WP.V5.Stage1.PositiveFunctional.orbitalFunctional_cutoff_independent, WP.V5.Stage1.PositiveFunctional.positive_orbital_functional_smooth_source") (uses := "v5:def:positive-orbital-fiber, v5:def:positive-simple-waist-weight, v5:eq:boundary-profile, v5:eq:positive-cap-series, v5:lem:parameter")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-orbital-functional", citation := "T.2 — The simple and nonsimple planar orbital functional", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 83, endLine := 96 } }] }
%%%

*T.2 — The simple and nonsimple planar orbital functional.*

Define $`\Omega_\lambda=\Omega_\lambda^{\rm s}+\Omega_\lambda^{\rm ns}` by the exact integrals (T.2), with simple prefactor $`\lambda/(Px)` and nonsimple prefactor $`\lambda x^{a-1}/(a!k!P^k)` over $`a\ge0,k\ge1,a+k\ge3`; sum once over the choice of root-attaching slot and use cap factors for every other slot.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The complete SAME-source simple+nonsimple functional is defined by the exact original physical WP integrals and coefficient normalization. Its actual fibre integrals and full stable Nat-by-Nat sum are finite, Borel on every positive fibre, continuous at every positive density and uniformly continuous on positive compact density intervals. Supporting cutoffs are proved irrelevant. Same normal W0/Slices/M/N bind all intrinsic geometry and measures. The ambient normalized-carrier-to-M producer, WP mean/concentration and common actual source construction remain separately recorded; no orbital limit is assumed.
:::

:::proof "v5:eq:positive-orbital-functional"

Definition; retain the exact factorials, cusp weight and every length-twist factor.

:::

:::proposition "v5:prop:positive-functional-finite-continuous" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.PositiveFunctional.positive_orbital_functional_smooth_source, WP.V5.Stage1.PositiveFunctional.actual_density_normalization, WP.V5.Stage1.PositiveFunctional.orbitalFunctional_eq_source, WP.V5.Stage1.PositiveFunctional.orbitalFunctional_cutoff_independent, WP.V5.Stage1.PositiveFunctional.wp_positive_orbital_functional_smooth_source, WP.V5.Stage1.PositiveFunctional.wp_orbitalFunctional_eq_source, WP.V5.Stage1.PositiveFunctional.wp_orbitalFunctional_cutoff_independent")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finiteness and density continuity of the orbital functional", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 97, endLine := 132 } }] }
%%%

*Finiteness and density continuity of the orbital functional.*

For $`\operatorname{supp}H\subset[-T,T]`, only carrier types $`a+k-2\le2T/\pi`, $`\sum L_i\le2T` contribute. On every fiber $`|A_H|\le C_T\|H\|_\infty` and $`|I_H|\le C_T\|H\|_\infty V`; $`|J_H(L)|\le C_{T,H}(1+|\log L|)` near zero. Consequently $`\Omega_\lambda(H)` is finite and continuous in $`0<\lambda<\infty`.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The joint WP realization supplies measurable fibre functions, integrable weighted terms and finite support in the carrier types. The source formula and cutoff independence identify the same functional on all positive densities, with continuity on that interval.
:::

:::proof "v5:prop:positive-functional-finite-continuous" (uses := "v5:claim:simple-logarithmic-repetition-bound, v5:eq:positive-cap-series, v5:eq:positive-orbital-functional, v5:ext:huang-every-fiber-integration, v5:ext:huang-normalized-carrier, v5:lem:primitive-count")

Combine Huang carrier area/perimeter and Borel facts, the primitive count, bounded repetitions and L dL integrability of the simple logarithm.

:::

:::proposition "v5:claim:simple-logarithmic-repetition-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.simple_waist_logarithmic_bound, WP.Task2.CoefficientsWindows.simple_waist_integrated_cutoff, WP.V5.Stage1.PositiveFunctional.wp_positive_orbital_functional_smooth_source") (uses := "v5:def:positive-simple-waist-weight")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The deterministic logarithmic simple-waist repetition bound", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 128, endLine := 132 } }] }
%%%

*The deterministic logarithmic simple-waist repetition bound.*

For each fixed even compact smooth H supported in \[-T,T\], $`|J_H(L)|\le C_{T,H}(1+|\log L|)` near L=0. Therefore its absolute short-waist integral against any density bounded by C times L dL is at most $`C'_{T,H}d^2(1+|\log d|)`.

*Parameters and scope.* Fixed support T and fixed test H 0<L<=d with d sufficiently small; a separately supplied nonnegative L dL intensity bound

*Formalization boundary.* The two original estimates bound the short-waist weight by a logarithmic envelope and control its integral against L dL. The realized smooth-source theorem supplies fibre measurability and continuity in the positive density.
:::

:::proof "v5:claim:simple-logarithmic-repetition-bound"

Bound each repetition by a constant times 1/r and sum through r<=T/L; integrate the logarithm explicitly. This analytic estimate is independent of cusp density and genus.

:::

:::definition "v5:def:positive-distinguished-gluing-data" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.DisjointCarriers.canonical_nonsimple_pair_joint_cut, WP.V5.Stage1.DisjointTemplate.source_disjoint_pair_unique_cut_catalogue_of_coherent_hom, WP.V5.CutFullSupport.record_catalogue, WP.V5.Stage1.PairSlots.pair_pattern_fibre_seams, WP.V5.Stage1.CarrierCut.carrierSlots_eq_edges_add_internal, WP.V5.Stage1.CarrierFamily.source_outside_slots, WP.V5.Stage1.CarrierFamily.source_cusps, WP.V5.Stage1.CarrierFamily.source_euler, WP.V5.Stage1.CutClassified.outside_partition, WP.V5.Stage1.CarrierFamily.actual_two_root_orbit_cut_dictionary") (uses := "v5:def:normalized-carrier, v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "228", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — One or two distinguished-carrier graph data", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 144, endLine := 158 } }] }
%%%

*One or two distinguished-carrier graph data.*

Choose $`c\in\{1,2\}` fixed carrier types, total genus h0, cusp count a0 and k slots; pair sigma slot pairs and partition the rest into b nonempty exterior blocks. Connected graphs have k-sigma edges, b+c vertices, $`\sum g_i=g-h_0-k+\sigma+b+c-1`, $`\sum k_i=k-2\sigma`, $`\sum a_i=n-a_0`. Classify exteriors as u planar degree-one, v planar degree-two and w stable vertices.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The actual one- or two-distinguished-carrier joint cut recovers its uniquely recorded complement graph. The geometric half-side pairing retains both self-paired slots and seams between carriers, with actual exterior slot and cusp labels. The exact Euler and half-side conservation identities and exterior classification use this same marked cut. The source geometry inherits the registered finitely generated core and coherent lift where indicated by the audit. The canonical joint-cut type reads the same physical interiors and marked frontier directly. Its proof retains the single registered convex-core input. The same source disjoint-pair cut catalogue takes the registered coherent homomorphism existence as an explicit ordinary premise. The original lift and both original frontier catalogues agree with those in the canonical statement. Finite-generation convex-core geometry is its remaining registered proof dependency.
:::

:::proof "v5:def:positive-distinguished-gluing-data"

Definition of the genuine cut graph, preserving seams.

:::

:::proposition "v5:eq:positive-stable-complexity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.stable_exterior_complexity") (uses := "v5:def:positive-distinguished-gluing-data")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-stable-complexity", citation := "T.3 — Total stable exterior complexity", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 159, endLine := 161 } }] }
%%%

*T.3 — Total stable exterior complexity.*

For one or two fixed distinguished carriers the stable exterior complexities sum to $`H=2g-2h_0-k+2c-2+u`; for sufficiently large g one has $`w\ge1`.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* Summing 2ℓᵢ − 2 + pᵢ over stable exterior vertices and substituting the genus and slot equations gives exactly 2g − 2h₀ − k + 2c − 2 + u. The registered proof treats both values of c.
:::

:::proof "v5:eq:positive-stable-complexity"

Substitute the genus, degree and Euler-characteristic equations of the cut graph.

:::

:::proposition "v5:prop:positive-ordered-slot-integration" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.PairKernelFold.actual_ordered_signed_pair_expectation_coefficient, WP.V5.Stage1.PairKernelFold.nestedPrintedIntegral_eq_originalOrderedCoefficientIntegral, WP.V5.Stage1.PairKernelFold.printed_signed_exterior_eq_orderedCoefficient, WP.V5.Stage1.PairKernelFold.printed_signed_exterior_infeasible, WP.V5.Stage1.PairTypedOuter.joint_ordered_signed_coefficient") (uses := "v5:def:positive-distinguished-gluing-data, v5:def:positive-orbital-fiber")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Exact cusp-label and ordered two-carrier integration", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 164, endLine := 184 } }] }
%%%

*Exact cusp-label and ordered two-carrier integration.*

Apart from fixed normalized carrier factors, the exact cusp sum has prefactor $`nP^{\sigma-k}/\prod_{j=1}^c a_{0,j}!` and ratio $`[z^{n-a_0}]G/[z^{n-1}]\Phi_g'`. The length-twist measure is $`\prod_e y_e\,dy_e` over the k-sigma actual edges. For ordered disjoint carriers divide by $`k_1!k_2!` for their separate slot labels, with no carrier-exchange factor.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The ordered test integral is computed using the same supporting pieces for both carriers. The signed exterior equality, infeasible cases and slot-label normalization are retained without permuting the pair.
:::

:::proof "v5:prop:positive-ordered-slot-integration" (uses := "v5:ext:huang-every-fiber-integration, v5:ext:mir-integration, v5:rev:lem:disjoint-carriers")

Use the disjoint-carriers cutting/regluing bijection and the multicurve integration formula; count inherited cusp labels exactly once. The c=2 specialization requires this paper proof.

:::

:::proposition "v5:eq:positive-coefficient-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.ClassifiedCoefficient.classified_parent_coefficient_transfer, WP.V5.Stage1.ClassifiedCoefficient.wp_classified_parent_coefficient_transfer") (uses := "v5:def:positive-distinguished-gluing-data, v5:eq:H8")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-coefficient-bound", citation := "T.4 — A graph coefficient ratio bounded at the parent saddle", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 189, endLine := 192 } }] }
%%%

*T.4 — A graph coefficient ratio bounded at the parent saddle.*

At $`(2g-1)\Psi(x_g)=n-1`, for every fixed admissible graph numerator G, $`[z^{n-a_0}]G/[z^{n-1}]\Phi_g'\le Cx_g^{a_0-1}G(x_g)/\Phi_g'(x_g)`, uniformly on compact positive density and fixed length intervals.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The parent coefficient transfer on the realized intersection theory retains the shift n−a₀, the power x\_g^(a₀−1) and the derivative normalization at the same saddle.
:::

:::proof "v5:eq:positive-coefficient-bound" (uses := "v5:eq:positive-stable-complexity, v5:lem:convolution, v5:prop:local-limit, v5:prop:positive-ordered-slot-integration")

Combine the positive numerator convolution point-mass upper bound with the denominator local limit.

:::

:::proposition "v5:eq:positive-graph-power" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.ProfilePower.actual_profile_kernel_polynomial_bound, WP.V5.Stage1.LeadingLimit.actual_complete_kernel_fixed_density_uniform, WP.V5.Stage1.ProfilePower.wp_actual_profile_kernel_polynomial_bound, WP.V5.Stage1.LeadingLimit.wp_actual_complete_kernel_fixed_density_uniform")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-graph-power", citation := "T.5 — The fully summed one/two-carrier graph weight", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 200, endLine := 202 } }] }
%%%

*T.5 — The fully summed one/two-carrier graph weight.*

The integrated graph weight summed over all exterior cusp and genus allocations is $`O(g^{2c+1-2h_0-k+u-w})`. Constants may depend on the fixed types, lengths, support and a compact density interval.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The uniform bound for a connected cut profile uses one or two carriers, the total distinguished genus, the slots and the complementary vertex counts. Its exponent is exactly 2c+1−2h₀−k+u−w, with the compact length range retained.
:::

:::proof "v5:eq:positive-graph-power" (uses := "v5:eq:positive-coefficient-bound, v5:eq:positive-stable-complexity, v5:eq:sublinear-stable-envelope, v5:prop:positive-ordered-slot-integration")

Use the actual stable envelope and its Gamma convolution, the exact cusp prefactor n=O(g), and the saddle coefficient bound.

:::

:::proposition "v5:prop:positive-leading-graph-classification" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.ProfilePower.actual_profile_kernel_polynomial_bound, WP.V5.Stage1.ProfileAggregate.sourceExponent_le, WP.V5.Stage1.ProfileAggregate.sourceExponent_eq_iff, WP.V5.Stage1.ProfileAggregate.nonleading_sourceExponent_le, WP.V5.Stage1.cutAllocationLeading_cutData, WP.V5.Stage1.TwoRootLeading.leadingAttachmentEquiv, WP.V5.AHPairWindows.original_nonleading_huang_cut_volume_positive_bound, WP.V5.AHJointAllocation.actual_nonleading_orbital_pattern_positive_bound, WP.V5.AHPairWindows.joint_profile_kernel_bound, WP.V5.AHPairWindows.joint_nonleading_cut_bound, WP.V5.AHPairWindows.joint_nonleading_pattern_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Only the single-root planar trees are leading", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 205, endLine := 214 } }] }
%%%

*Only the single-root planar trees are leading.*

Connectedness forces the exponent in (T.5) to be at most $`c+2-2h_0-v-2w-\sigma\le c`. Equality holds only for $`h_0=v=\sigma=0,w=1,k=u+c`: planar distinguished carriers attach once each to one genus-g root of degree c, with all other exterior vertices planar caps. Every other graph is $`O(g^{c-1})`.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The actual profile bound is paired with the original exponent classification, attachment bijection, full nonleading stratum bound and the estimate on each physical length box. The WP source is fixed before the tests.
:::

:::proof "v5:prop:positive-leading-graph-classification" (uses := "v5:def:positive-distinguished-gluing-data, v5:eq:positive-graph-power, v5:eq:positive-stable-complexity")

Use edge >= vertex-1 and the exact stable-complexity identity; retain integer strictness for the nonleading power loss.

:::

:::proposition "v5:prop:positive-leading-moment-factorization" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.AHJointKernel.original_huang_disjoint_cut_volume_eq_joint_types, WP.V5.OrbitalS2.planar_profile_limit_eq_printed_product, WP.V5.OrbitalLeadingPair.actual_leading_type_eq_printed_product, WP.V5.NonsimpleL2.original_normalized_disjoint_cut_volume_tendsto, WP.V5.NonsimpleL2.original_nonsimple_second_moment_from_physical_cut, WP.V5.NonsimpleFirstMean.original_nonsimple_probability_mean, WP.V5.AHPairWindows.original_positive_signed_disjoint_nonsimple_mixed, WP.V5.AHPairWindows.original_positive_signed_disjoint_cut_expectation, WP.V5.AHPairWindows.original_positive_signed_leading_cut_expectation, WP.V5.Stage1.LeadingLimit.actual_complete_kernel_fixed_density_uniform, WP.V5.Stage1.CapProductTails.actual_cap_product_uniform_truncation, WP.V5.AHPairWindows.joint_signed_pair_moment, WP.V5.AHPairWindows.joint_signed_leading_factorization")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Leading one/two-carrier moments and cap-tail removal", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 216, endLine := 237 } }] }
%%%

*Leading one/two-carrier moments and cap-tail removal.*

The one-carrier leading coefficient is $`nx_g^{a_0-1}`, the two-ordered-carrier coefficient $`n^2x_g^{a_0-2}`. Bounded boundary factors multiply and the separate slot-label factorials give exactly the product of the two one-carrier limits. Cap truncations may be removed uniformly on compact density and length boxes.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The disjoint mixed trace and the leading signed cut term both use the physical labelled model. The profile limit, compact kernel convergence and uniform cap truncation retain both ordered factors and the normalization by the square of the genus.
:::

:::proof "v5:prop:positive-leading-moment-factorization" (uses := "v5:eq:positive-cap-series, v5:eq:positive-coefficient-bound, v5:eq:positive-root-derivative, v5:prop:bounded-boundaries, v5:prop:positive-leading-graph-classification, v5:prop:positive-ordered-slot-integration")

First truncate the cap degree; fixed shifts have the parent local mass, and the uniform point-mass bound dominates the remaining positive cap series.

:::

:::proposition "v5:eq:positive-root-derivative" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.positive_root_derivative, WP.Task2.CoefficientsWindows.wp_positive_root_derivative")
%%%
source := { document := "paper-v5", spans := #[{ page := "229", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-root-derivative", citation := "T.6 — The twice-marked root factor", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 218, endLine := 220 } }] }
%%%

*T.6 — The twice-marked root factor.*

At the parent saddle, $`\Phi_g''(x_g)/\Phi_g'(x_g)\sim n/x_g` as $`g\to\infty`, $`n/g\to\lambda\in(0,\infty)`.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The normalized ratio of second and first derivatives tends to one after division by n/x\_g along every positive-density saddle sequence.
:::

:::proof "v5:eq:positive-root-derivative" (uses := "v5:eq:TL30, v5:prop:local-limit")

Apply the marking asymptotic and local limit; the extra-mark mean shift is O(1).

:::

:::proposition "v5:prop:positive-union-carrier-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.NSSecond.actual_original_cut_pair_shape_wp_canonical, WP.V5.NSSecond.measurable_cutPairShapeObservable, WP.V5.NSSecond.exists_bounded_actual_unionPairFibre, WP.V5.NSSecond.actual_original_cut_pair_wp_fibre_readout_canonical, WP.V5.NSSecond.actual_full_core_pair_signed_wp_slice_integral_eq, WP.V5.NSSecond.actual_cut_nonsimple_pair_unique_lift, WP.V5.NSSecond.actual_cut_pair_full_hull_iff_support_image, WP.V5.NSSecond.actual_intrinsic_signed_pair_sum_eq_union_fibre, WP.V5.NSSecond.actual_native_pair_rooted_wp_bound, WP.V5.NSSecond.actual_intersectingPairSum_measurable, WP.V5.NSSecond.native_pair_carrier_signed_eq, WP.V5.NSSecond.native_pair_carrier_variation_le, WP.V5.NSSecond.joint_pair_rooted_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "230", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Intersecting or coincident geodesic pairs form one bounded carrier", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 250, endLine := 269 } }] }
%%%

*Intersecting or coincident geodesic pairs form one bounded carrier.*

Two intersecting fixed-length geodesic images have one filled connected union carrier of bounded complexity and perimeter; the source asserts both area and boundary length are at most $`2(\ell_{\gamma_1}+\ell_{\gamma_2})`. Ordered jointly filling pairs define an invariant bounded Borel fiber statistic. Their total expectation, including coincident images and bounded nonsimple repetitions, is $`O(g)`.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The actual native moment includes coincident and intersecting images. Its signed sum is measurable and integrable. The sum of the absolute contributions has expectation at most C times the two test bounds times g, and the normalized expectation is bounded by the same coefficient divided by g.
:::

:::proof "v5:prop:positive-union-carrier-bound" (uses := "v5:claim:union-carrier-geometry, v5:eq:positive-graph-power, v5:ext:huang-every-fiber-integration, v5:ext:huang-normalized-carrier, v5:lem:primitive-count")

Adapt Huang divergence-field argument to the connected union graph, bound the number of pairs by the primitive count and apply the c=1 graph bound. This adaptation is paper-new; preserve and review the source factor 2.

:::

:::proposition "v5:claim:union-carrier-geometry" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.NSSecond.actual_original_cut_pair_shape_wp_canonical, WP.V5.NSSecond.measurable_cutPairShapeObservable, WP.V5.NSSecond.exists_bounded_actual_unionPairFibre, WP.V5.NSSecond.actual_original_cut_pair_wp_fibre_readout_canonical, WP.V5.NSSecond.actual_full_core_pair_signed_wp_slice_integral_eq, WP.V5.NSSecond.actual_cut_nonsimple_pair_unique_lift, WP.V5.NSSecond.actual_cut_pair_full_hull_iff_support_image, WP.V5.NSSecond.actual_intrinsic_signed_pair_sum_eq_union_fibre, WP.V5.NSSecond.joint_pair_rooted_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "230", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Bounded geometry of a connected union of geodesic images", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 255, endLine := 264 } }] }
%%%

*Bounded geometry of a connected union of geodesic images.*

Two intersecting geodesic images of fixed bounded lengths fill a connected normalized union carrier of bounded complexity and perimeter. The source asserts both its area and boundary length are at most $`2(\ell_{\gamma_1}+\ell_{\gamma_2})`. Weighted ordered pairs jointly filling it form an invariant bounded Borel fiber statistic once the primitive-count bound is applied. No expected O(g) or O(n) count is part of this deterministic assertion.

*Parameters and scope.* Two geodesic images meeting on one finite-area hyperbolic surface Both lengths bounded by a fixed support T; ordered pair weights as in A\_H

*Formalization boundary.* The signed sum is taken on actual rooted union carriers and agrees with the intersecting-pair sum. Every record has both area and perimeter bounded by twice the combined length. The intrinsic fibre, support and unique-lift identities use the same cuts.
:::

:::proof "v5:claim:union-carrier-geometry" (uses := "v5:ext:huang-every-fiber-integration, v5:ext:huang-normalized-carrier, v5:lem:primitive-count")

Adapt Huang divergence-field construction to the connected union graph, retain all carrier slots and use the finite primitive bound for the fiber count. The stronger area factor asserted in the source remains a paper proof obligation.

:::

:::lemma_ "v5:rev:lem:disjoint-carriers" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.DisjointCarriers.canonical_pair_exact_filled_union_cut, WP.V5.Stage1.DisjointCarriers.canonical_reglued_carriers_recover_exact_union_cut, WP.V5.Stage1.DisjointCarriers.actual_prescribed_filled_pair_regluing_canonical, WP.V5.Stage1.DisjointCarriers.joint_canonical_pair_exact_filled_union_cut, WP.V5.Stage1.DisjointCarriers.joint_canonical_reglued_carriers_recover_exact_union_cut, WP.V5.Stage1.DisjointCarriers.joint_actual_prescribed_filled_pair_regluing_canonical") (uses := "v5:def:normalized-carrier, v5:def:positive-distinguished-gluing-data")
%%%
source := { document := "paper-v5", spans := #[{ page := "230", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:disjoint-carriers", citation := "T.1 — Disjoint nonsimple geodesics have carriers with disjoint interiors", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 281, endLine := 298 } }] }
%%%

*T.1 — Disjoint nonsimple geodesics have carriers with disjoint interiors.*

Two primitive nonsimple closed geodesics with disjoint images have normalized carriers with disjoint interiors. Every slot geodesic of one either is disjoint from the other or is a common seam with carriers on opposite sides. Remaining complementary components are stable geodesic-boundary surfaces. Cutting and gluing the resulting two-distinguished-carrier graph are inverse constructions.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The canonical cut separates the two filled interiors and identifies each common seam with the paired incidence between the two marked vertices. The exact converse and prescribed regluing recover the carrier interiors, primitive weights and the union of boundary catalogues. The original WP peripheral system supplies the required cusp labels.
:::

:::proof "v5:rev:lem:disjoint-carriers" (uses := "v5:ext:geodesic-uniqueness, v5:ext:huang-normalized-carrier")

First exclude the second curve from the first filled carrier using disks, cusps, annuli and uniqueness of hyperbolic geodesic arcs. Then exclude interior overlap by the collar decomposition; crossing slots would force overlap, so only common seams remain.

:::

:::proposition "v5:prop:positive-nonsimple-second-moment" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.NonsimpleL2.original_nonsimple_mixed_second_moment, WP.V5.NonsimpleL2.original_nonsimple_signed_l2_data, WP.V5.NonsimpleL2.wp_original_nonsimple_mixed_second_moment, WP.V5.NonsimpleL2.wp_original_nonsimple_signed_l2_data")
%%%
source := { document := "paper-v5", spans := #[{ page := "231", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Nonsimple orbital moments and L2 concentration", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 391, endLine := 402 } }] }
%%%

*Nonsimple orbital moments and L2 concentration.*

For fixed tests $`H_1,H_2`, $`g^{-2}\mathbb E[\mathcal O_X^{\rm ns}(H_1)\mathcal O_X^{\rm ns}(H_2)]\to\Omega_\lambda^{\rm ns}(H_1)\Omega_\lambda^{\rm ns}(H_2)`; together with the first moment this proves L2 concentration.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The mixed nonsimple moment divided by g² converges to the product of the two nonsimple functionals. The signed centered second moment tends to zero on the same WP probability spaces.
:::

:::proof "v5:prop:positive-nonsimple-second-moment" (uses := "v5:eq:positive-graph-power, v5:prop:positive-leading-moment-factorization, v5:prop:positive-union-carrier-bound, v5:rev:lem:disjoint-carriers")

Disjoint images use the two-carrier graph and leading factorization; intersecting/coincident images cost O(g).

:::

:::proposition "v5:prop:positive-simple-truncated-moments" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.SimpleTruncatedMoments.positive_simple_truncated_moments, WP.V5.Stage1.SimpleTruncatedMoments.wp_positive_simple_truncated_moments")
%%%
source := { document := "paper-v5", spans := #[{ page := "231", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Simple waist moments away from zero", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 404, endLine := 420 } }] }
%%%

*Simple waist moments away from zero.*

For waist lengths in a fixed $`[d,T]`, $`d>0`, the simple orbital statistic has limiting mean $`\Omega_\lambda^{\rm s}` and L2 concentration. Nonseparating edges cost O(1), positive-genus separations O(g^-1); only two caps attached to one degree-two root give an order-g^2 second moment. All other pairs and the diagonal cost O(g).

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* For every d > 0 the joint WP law gives eventual square integrability and convergence of the normalized first and second moments to the truncated mean and its square. The normalized variance and the centered second moment tend to zero.
:::

:::proof "v5:prop:positive-simple-truncated-moments" (uses := "v5:eq:positive-coefficient-bound, v5:eq:positive-root-derivative, v5:eq:sublinear-stable-envelope, v5:ext:mir-integration, v5:prop:bounded-boundaries, v5:prop:positive-union-carrier-bound")

Apply the simple multicurve formula, the stable envelope, the root derivative and boundary factorization.

:::

:::proposition "v5:prop:positive-short-waist-cutoff" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.SmallWaist.original_positive_density_short_waist_removal, WP.V5.Stage1.SmallWaist.wp_original_positive_density_short_waist_removal")
%%%
source := { document := "paper-v5", spans := #[{ page := "232", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform L1 removal of the short simple-waist tail", text := some { path := "source/arxiv-v5/appN-positive-density-orbits.tex", startLine := 422, endLine := 436 } }] }
%%%

*Uniform L1 removal of the short simple-waist tail.*

For fixed support, $`g^{-1}\mathbb E\sum_{\gamma\ \mathrm{simple,unoriented},\ell_\gamma<d}|J_H(\ell_\gamma)|\le C_{T,H}d^2(1+|\log d|)`, uniformly on compact positive density intervals. The same controls the limiting integral. The full orbital statistic has a uniform normalized fixed-support first moment.

*Parameters and scope.* g tends to infinity; n/g stays in a fixed compact subset of (0,infinity) P=2pi^2, x=X(Y\_lambda), 2Psi(x)=lambda H is an even compact smooth length test supported in \[-T,T\] Carrier types, c in \{1,2\}, length boxes and complexities are fixed before genus

*Formalization boundary.* The same short-waist bound applies to the normalized WP expectation and to the removed part of the integral. The factor d²(1+|log d|) tends to zero, so the truncated simple limit persists after removal of the cutoff.
:::

:::proof "v5:prop:positive-short-waist-cutoff" (uses := "v5:claim:simple-logarithmic-repetition-bound, v5:def:positive-simple-waist-weight, v5:eq:positive-coefficient-bound")

Use the one-edge coefficient bound down to zero and the logarithmic repetition bound; let d decrease after the surface limit.

:::

:::proposition "v5:eq:cusp-endpoint-scales" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.cusp_parent_endpoint_scales")
%%%
source := { document := "paper-v5", spans := #[{ page := "232", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-endpoint-scales", citation := "U.1 — Endpoint scales at the parent saddle", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 28, endLine := 32 } }] }
%%%

*U.1 — Endpoint scales at the parent saddle.*

If $`g\to\infty` and $`n/g\to\infty`, then $`\epsilon=1-x_g/x_c\sim5g/(2n)`, $`\rho(x_g)\asymp\epsilon^{1/2}` and $`\mathcal S(x_g)\asymp\epsilon^{5/4}`.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. All original public components are proved with unchanged full statements and parameters. The finite graph result uses the actual unweighted graph matrix and does not supply surface discretization. The iid sum preserves its exact old denotation by a full function equality; no new moment premises are added. Ordinary WP/source realizations and overall stage-one completion remain separate.
:::

:::proof "v5:eq:cusp-endpoint-scales" (uses := "v5:eq:P10, v5:eq:TL36")

Use the parameter endpoint expansions and density asymptotic.

:::

:::proposition "v5:claim:cusp-endpoint-coefficient-envelope" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.CuspEndpoint.actual_stable_allocation_cusp_mass_ge, WP.V5.Stage1.CuspEndpoint.classified_endpoint_point_mass_ge, WP.V5.Stage1.CuspEndpoint.classified_endpoint_point_mass_two_sided, WP.V5.Stage1.CuspEndpoint.actual_fixed_graph_inverse_sigma_endpoint, WP.V5.Stage1.CuspEndpoint.actual_leading_cap_mass_endpoint_uniform, WP.V5.Stage1.CuspEndpoint.actual_marked_parent_mass_ratio_endpoint, WP.V5.Stage1.CuspEndpoint.actual_marked_parent_mass_endpoint, WP.V5.Stage1.CuspEndpoint.actual_stable_marked_local_mass_ge_on_window, WP.V5.Stage1.CuspEndpoint.actual_stable_marked_integer_band_mass_ge, WP.V5.Stage1.CuspEndpoint.actual_fixed_stable_mark_mass_prefix, WP.V5.Stage1.StableGenusGamma.actual_stable_genus_gamma_bound, WP.V5.Stage1.PairKernelFold.actual_signed_ordered_profile_source_envelope, WP.V5.Stage1.PairKernelFold.actual_signed_ordered_profile_source_integral_envelope, WP.V5.Stage1.ClassifiedCoefficient.classified_parent_coefficient_transfer, WP.V5.Stage1.CuspEndpoint.joint_classified_endpoint_mass, WP.V5.Stage1.CuspEndpoint.joint_marked_parent_ratio, WP.V5.Stage1.CuspEndpoint.joint_stable_gamma, WP.V5.Stage1.CuspEndpoint.joint_classified_parent_transfer, WP.V5.Stage1.CuspEndpoint.joint_signed_source_envelopes")
%%%
source := { document := "paper-v5", spans := #[{ page := "232", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Endpoint coefficient and stable-envelope primitives", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 45, endLine := 64 } }] }
%%%

*Endpoint coefficient and stable-envelope primitives.*

The point-mass comparison of (T.4) is uniform as $`x_g\to x_c`, both masses having scale $`\epsilon/\sqrt g` because $`H=2g+O(1)`. The actual stable envelope stays uniform after S and rho factors are displayed, with residual endpoint factor $`\mathcal S^D\rho^{(k-2\sigma-u-2v-1)/2}`, $`D=2g-1-H`, and Gamma convolution $`O(g^{-D-w+1})`.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The marked coefficient transfer, genus gamma convolution and two-sided mass bound retain the diverging-density endpoint scale. The same represented fibre supplies the pointwise and integrated signed pattern envelopes.

Background links: {bpref "v5:eq:positive-coefficient-bound"}[v5:eq:positive-coefficient-bound]; {bpref "v5:eq:sublinear-stable-envelope"}[v5:eq:sublinear-stable-envelope].
:::

:::proof "v5:claim:cusp-endpoint-coefficient-envelope" (uses := "v5:eq:cusp-endpoint-scales, v5:eq:gevrey-envelope, v5:lem:convolution, v5:prop:local-limit")

Use the original uniform local limit and envelope; this does not assume the later leading graph classification.

:::

:::proposition "v5:prop:cusp-endpoint-coefficient-transfer" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.AHPairWindows.original_dense_signed_leading_cut_expectation, WP.V5.Stage1.CuspEndpoint.actual_stable_allocation_cusp_mass_ge, WP.V5.Stage1.CuspEndpoint.classified_endpoint_point_mass_ge, WP.V5.Stage1.CuspEndpoint.classified_endpoint_point_mass_two_sided, WP.V5.Stage1.CuspEndpoint.actual_fixed_graph_inverse_sigma_endpoint, WP.V5.Stage1.CuspEndpoint.actual_leading_cap_mass_endpoint_uniform, WP.V5.Stage1.CuspEndpoint.actual_marked_parent_mass_ratio_endpoint, WP.V5.Stage1.CuspEndpoint.actual_marked_parent_mass_endpoint, WP.V5.Stage1.CuspEndpoint.actual_stable_marked_local_mass_ge_on_window, WP.V5.Stage1.CuspEndpoint.actual_stable_marked_integer_band_mass_ge, WP.V5.Stage1.CuspEndpoint.actual_fixed_stable_mark_mass_prefix, WP.V5.Stage1.StableGenusGamma.actual_stable_genus_gamma_bound, WP.V5.Stage1.PairKernelFold.actual_signed_ordered_profile_source_envelope, WP.V5.Stage1.PairKernelFold.actual_signed_ordered_profile_source_integral_envelope, WP.V5.Stage1.ClassifiedCoefficient.classified_parent_coefficient_transfer, WP.V5.AHPairWindows.original_disjoint_nonsimple_wp_two_root_volume, WP.V5.AHPairWindows.original_dense_signed_disjoint_cut_expectation, WP.V5.Stage1.CuspEndpoint.actual_leading_cap_mass_ratio_endpoint, WP.V5.Stage1.CuspEndpoint.actual_second_mark_model_shift_negligible, WP.V5.Stage1.CuspEndpoint.joint_classified_endpoint_mass, WP.V5.Stage1.CuspEndpoint.joint_marked_parent_ratio, WP.V5.Stage1.CuspEndpoint.joint_stable_gamma, WP.V5.Stage1.CuspEndpoint.joint_classified_parent_transfer, WP.V5.Stage1.CuspEndpoint.joint_dense_leading_pair, WP.V5.Stage1.CuspEndpoint.joint_dense_disjoint_pair, WP.V5.Stage1.CuspEndpoint.joint_leading_cap_ratio, WP.V5.Stage1.CuspEndpoint.joint_second_mark_shift, WP.V5.Stage1.CuspEndpoint.joint_signed_source_envelopes")
%%%
source := { document := "paper-v5", spans := #[{ page := "232", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform endpoint coefficient scales and leading moments", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 45, endLine := 91 } }] }
%%%

*Uniform endpoint coefficient scales and leading moments.*

The coefficient-ratio bound (T.4) remains uniform up to $`x_c`: numerator and denominator point-mass scales are comparable to $`\epsilon/\sqrt g`, since $`H=2g+O(1)`. The marking shift is $`O(\Psi(x_g))=o(\sqrt g/\epsilon)`, so fixed cap shifts and the twice-marked root preserve parent local masses. The stable envelope holds up to the endpoint with every S,rho factor explicit. Leading carrier limits are $`\Omega_\infty^{\rm ns}` and its product.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* Both choices of carrier count use the marked parent estimate. The cap ratio and second mark shift are combined with the original signed cut expectations, preserving the pair normalization and the nonleading error.

Background links: {bpref "v5:eq:positive-root-derivative"}[v5:eq:positive-root-derivative].
:::

:::proof "v5:prop:cusp-endpoint-coefficient-transfer" (uses := "v5:claim:cusp-endpoint-coefficient-envelope, v5:eq:TL30, v5:eq:cusp-carrier-bound, v5:eq:cusp-endpoint-scales, v5:eq:positive-cap-series, v5:ext:fixed-genus, v5:prop:bounded-boundaries, v5:prop:local-limit")

Use the uniform marked envelope/local limit, critical cap summability and bounded-boundary theorem. Keep the scale comparison explicit.

:::

:::proposition "v5:eq:cusp-carrier-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.ClassifiedWeight.actual_classified_weight_cusp_endpoint_bound, WP.joint_classified_weight_cusp_endpoint_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-carrier-bound", citation := "U.2 — The endpoint-uniform distinguished-carrier graph bound", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 65, endLine := 70 } }] }
%%%

*U.2 — The endpoint-uniform distinguished-carrier graph bound.*

For $`c\in\{1,2\}`, the graph weight divided by $`n^c` is at most $`Cg^{-r}\epsilon^B`, where $`r=2h_0+k-u+w-c-1` and $`B=(5h_0+3(k-u-c)-\sigma-v)/2`. For large g, connectedness gives $`r\ge2h_0+v+2w+\sigma-2\ge0` and $`B\ge5h_0/2+v+3(w-1)/2+\sigma\ge0`; only the planar single-root tree has r=0.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* At revision b150dae55b the registered proofs and types passed the joint dependency check with standard axioms only. Explicit hypotheses and their realizations are reviewed separately. The original classified WP carrier graph weight, with all ordered exterior genus/cusp allocations and physical carrier volumes, obeys the endpoint bound F/n^c ≤ C·g^(−r)·ε^B uniformly over the fixed boundary box. The MZ and GIKM inputs remain. Matching the weights to unrestricted orbit integration is a separate target.
:::

:::proof "v5:eq:cusp-carrier-bound" (uses := "v5:claim:cusp-endpoint-coefficient-envelope, v5:eq:positive-stable-complexity, v5:prop:positive-ordered-slot-integration")

Keep every S and rho endpoint power, the Gamma convolution, and the exact labeled n prefactor before normalizing.

:::

:::proposition "v5:prop:cusp-diverging-genus-orbital-law" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.DenseSimple.actual_one_edge_class_cusp_endpoint_bound, WP.V5.DenseSimple.actual_one_edge_orbit_class_cusp_endpoint_bound, WP.V5.Stage1.OtherDisjointPairs.actual_two_edge_profile_cusp_endpoint_bound, WP.V5.Stage1.OtherDisjointPairs.original_nonstar_two_edge_wp_endpoint_bound, WP.V5.Stage1.TwoPlanarCaps.original_dense_two_cap_product_wp_moment, WP.V5.DenseSimple.original_dense_simple_wp_mean_square_zero, WP.V5.DenseSimple.original_full_simple_endpoint_waist_l1, WP.V5.DenseFullL1.original_cusp_diverging_genus_orbital_law, WP.V5.Spectral.CuspUniform.actual_full_orbital_uniform_first_moment, WP.V5.Stage1.RegularizedHeat.CuspDenseComplex.theta_zero_signed_simple_mean, WP.V5.AHPairWindows.original_dense_signed_leading_cut_expectation, WP.V5.DenseOverlap.actual_intersecting_pair_wp_dense, WP.V5.Stage1.SmallWaist.original_all_density_short_waist_removal, WP.V5.CuspComplete.joint_simple_waist_l1, WP.V5.CuspComplete.joint_diverging_orbital_l1, WP.V5.CuspComplete.joint_simple_second_moment, WP.V5.CuspComplete.joint_uniform_first_moment, WP.V5.CuspComplete.joint_waist_removal")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Orbital concentration at the endpoint for diverging genus", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 93, endLine := 117 } }] }
%%%

*Orbital concentration at the endpoint for diverging genus.*

The n-normalized orbital statistic converges in L1 to $`\Omega_\infty` when $`g\to\infty`, $`n/g\to\infty`. Intersecting and coincident pairs cost O(n), nonleading disjoint graphs vanish, and the short-waist error is $`O(d^2(1+|\log d|))`. Fixed-support first moments divided by n are uniformly bounded for $`n/g\ge\lambda_0>0`.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* For diverging genus the same signed orbital statistic has the printed limit. The simple second moment, actual pair terms and short-waist removal use the same WP sequence. The first moment bound is uniform for all sufficiently large genus and every n above the given positive density floor.

Background links: {bpref "v5:prop:positive-short-waist-cutoff"}[v5:prop:positive-short-waist-cutoff]; {bpref "v5:prop:positive-union-carrier-bound"}[v5:prop:positive-union-carrier-bound].
:::

:::proof "v5:prop:cusp-diverging-genus-orbital-law" (uses := "v5:claim:simple-logarithmic-repetition-bound, v5:claim:union-carrier-geometry, v5:eq:cusp-carrier-bound, v5:eq:cusp-simple-bound, v5:prop:cusp-endpoint-coefficient-transfer, v5:rev:lem:disjoint-carriers")

Use endpoint carrier/simple graph exponents, endpoint leading factors and the positive-density concentration argument; combine with compact-density bounds for first-moment uniformity.

:::

:::proposition "v5:eq:cusp-simple-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.ClassifiedWeight.actual_simple_classified_weight_cusp_endpoint_bound, WP.joint_simple_classified_weight_cusp_endpoint_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-simple-bound", citation := "U.3 — The endpoint-uniform simple-edge graph bound", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 95, endLine := 99 } }] }
%%%

*U.3 — The endpoint-uniform simple-edge graph bound.*

For $`q\in\{1,2\}` simple cuts, graph weight divided by $`n^q` is at most $`Cg^{-r_s}\epsilon^{B_s}`, $`r_s=q-1-u+w`, $`B_s=(3q-3u-v)/2`. Connectedness makes both nonnegative; only q planar leaves attached to one genus-g root have r\_s=0.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* At revision b150dae55b the registered proofs and types passed the joint dependency check with standard axioms only. Explicit hypotheses and their realizations are reviewed separately. The original actual simple-cut WP allocation sum satisfies the endpoint bound F/n^q ≤ C·g^(−r\_s)·ε^B\_s including both q=1 and q=2, with its exact P^(−q) factor. The MZ and GIKM inputs remain. Unrestricted orbit realization is a separate target.
:::

:::proof "v5:eq:cusp-simple-bound" (uses := "v5:claim:cusp-endpoint-coefficient-envelope, v5:ext:mir-integration")

Use H=2g-2+u in the same exact envelope calculation.

:::

:::proposition "v5:prop:stable-genus-rooted-integration-extension" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.original_one_holed_torus_orbifold_volume, WP.V5.Spectral.labeled_boundary_weight_torus_halves, WP.V5.Spectral.SimpleOneEdge.actual_sphere_simple_one_edge_kernel, WP.V5.Spectral.SimpleOneEdge.actual_wp_simple_length_lintegral_all_stable, WP.V5.Spectral.SimpleOneEdge.actual_original_simple_orbital_integral_all_stable, WP.V5.Spectral.TypedCarrier.original_wp_fixed_carrier_integral_J15_canonical, WP.V5.GenuineChildCut.actual_joint_torus_volume, WP.V5.GenuineChildCut.actual_joint_torus_halves, WP.V5.GenuineChildCut.actual_joint_sphere_one_edge, WP.V5.GenuineChildCut.actual_joint_simple_law, WP.V5.GenuineChildCut.actual_joint_simple_orbital, WP.V5.GenuineChildCut.actual_joint_typed_carrier")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Rooted integration in every stable genus", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 121, endLine := 128 } }] }
%%%

*Rooted integration in every stable genus.*

The rooted identities cited for $`g\ge3` extend as exact Mirzakhani-type identities to every stable pair with $`n\ge3`. Each unpunctured one-holed torus component contributes its own factor 1/2 already contained in its orbifold volume; M such components give $`2^{-M}`.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The canonical WP realization gives the rooted formulas for stable surfaces with at least three cusps. The one-holed torus normalization and the product over all unmarked torus components account for the factor 2⁻ᴹ.
:::

:::proof "v5:prop:stable-genus-rooted-integration-extension" (uses := "v5:ext:huang-every-fiber-integration, v5:ext:mir-integration")

Carry out the componentwise orbifold symmetry calculation. The widened genus range is a paper extension, not a verbatim external theorem.

:::

:::proposition "v5:eq:cusp-fixed-genus-coefficients" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.fixedGenusMarkedCoefficient, WP.Task2.CoefficientsWindows.fixed_genus_stable_marked_coefficients, WP.Task2.CoefficientsWindows.fixed_genus_marked_boundary_factor, WP.joint_fixed_genus_marked_coefficients, WP.joint_fixed_genus_marked_boundary_factor")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-fixed-genus-coefficients", citation := "U.4 — Fixed-genus stable marked coefficients", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 141, endLine := 144 } }] }
%%%

*U.4 — Fixed-genus stable marked coefficients.*

For fixed $`l,p` stable before extra cusps and $`\alpha(l,p)=(5l-5)/2+p>0`, $`[z^j]\Phi_l^{(p)}(z)x_c^j\sim C_{l,p}j^{\alpha(l,p)-1}`. Bounded prescribed boundaries multiply by $`\prod\mathfrak b_{y_0}(L_i)`.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The source and declaration links were checked. Full verification of the registered proofs and their geometric or analytic inputs is pending. The stable-marked coefficients and full marked-radius consequence are proved from the existing Manin-Zograf input. The fixed-genus boundary factor is now proved by a direct consumer of the approved Hide-Thomas finite physical-boundary-box theorem, with the original type unchanged. Actual common moduli/WP realizations remain explicit.
:::

:::proof "v5:eq:cusp-fixed-genus-coefficients" (uses := "v5:ext:fixed-genus, v5:ext:hide-thomas-bounded-boundaries")

Differentiate the fixed-genus Manin–Zograf coefficients; apply the fixed-genus boundary asymptotic. The derivative normalization is a paper derivation.

:::

:::proposition "v5:prop:cusp-fixed-genus-convolution" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.FixedGenusConvolution.actual_mixed_boundary_product_critical_limit, WP.V5.FixedGenusClassified.actual_fixed_genus_labeled_weight_scaled_limit, WP.V5.FixedGenusClassified.actual_fixed_genus_simple_labeled_weight_scaled_limit, WP.V5.FixedGenusConvolution.stable_convolution_limit, WP.V5.FixedGenusConvolution.actual_unstable_cap_endpoint_product, WP.V5.FixedGenusConvolution.joint_actual_mixed_boundary_product_critical_limit, WP.V5.FixedGenusClassified.joint_actual_fixed_genus_labeled_weight_scaled_limit, WP.V5.FixedGenusClassified.joint_actual_fixed_genus_simple_labeled_weight_scaled_limit, WP.V5.FixedGenusConvolution.joint_actual_unstable_cap_endpoint_product")
%%%
source := { document := "paper-v5", spans := #[{ page := "233", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Stable power-law convolution with summable unstable factors", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 150, endLine := 167 } }] }
%%%

*Stable power-law convolution with summable unstable factors.*

Products of fixed-genus stable series have coefficient exponent $`A-1`, $`A=\sum_i\alpha_i>0`. Multiplication by unstable series with critical tails O(j^-3/2), or O(j^-5/2) for degree-one factors, multiplies by their finite endpoint values and preserves matching bounds on bounded boundary boxes.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The stable convolution has the explicit Gamma ratio and exponent A minus one. The mixed product has a uniform box majorant and its cap endpoint factor. Both labeled weight limits use the same joint geometry.
:::

:::proof "v5:prop:cusp-fixed-genus-convolution" (uses := "v5:eq:cusp-fixed-genus-coefficients, v5:ext:boundary-volume-majorant, v5:ext:fixed-genus")

Use a simplex Riemann sum with alpha\_i-1>-1, then split the unstable degree at fixed M and delta j; the far tail is O\_delta(j^(A-3/2)).

:::

:::proposition "v5:claim:carrier-fixed-genus-exponent-identity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.stableCoefficientExponent, WP.Task2.CoefficientsWindows.carrier_coefficient_exponent_identity, WP.Task2.CoefficientsWindows.simple_coefficient_exponent_identity")
%%%
source := { document := "paper-v5", spans := #[{ page := "234", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The fixed-genus carrier coefficient-exponent identity", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 169, endLine := 186 } }] }
%%%

*The fixed-genus carrier coefficient-exponent identity.*

For the distinguished-carrier gluing data, $`\alpha(l,p)=(5l-5)/2+p`, $`A=\sum_{\rm stable}\alpha(l_i,p_i)` and $`B=(5h_0+3(k-u-c)-\sigma-v)/2` satisfy $`c-1+\alpha(g,1)-A=B`. For q simple cuts the analogous coefficient exponent is q-B\_s with $`B_s=(3q-3u-v)/2`. These are algebraic genus/degree identities; they do not assume the diverging-genus graph bounds. Weak/no stable-exterior cases are handled separately by their coefficient tails.

*Parameters and scope.* Fixed stable parent genus g>=1 and one or two fixed carrier types Exterior stable pairs (l\_i,p\_i), u,v,w and actual paired slots sigma

*Formalization boundary.* Substitution of the connected genus and slot equations gives c minus one plus the parent exponent minus A equal to B for one and two carriers. The separate simple identity gives q minus the simple deficit. The labeled weight limits in the preceding convolution use these normalizations.
:::

:::proof "v5:claim:carrier-fixed-genus-exponent-identity" (uses := "v5:def:positive-distinguished-gluing-data, v5:eq:positive-stable-complexity")

Substitute the exact connected gluing genus and degree equations into the definitions of alpha and B, retaining unstable vertices separately.

:::

:::proposition "v5:prop:cusp-fixed-positive-genus-orbital-law" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1, WP.V5.CuspComplete.wp_original_full_orbital_cusp_dominated_l1")
%%%
source := { document := "paper-v5", spans := #[{ page := "234", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Orbital concentration at every fixed positive genus", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 169, endLine := 188 } }] }
%%%

*Orbital concentration at every fixed positive genus.*

For each fixed $`g\ge1`, the n-normalized orbital statistic converges in L1 to the same $`\Omega_\infty`. A c-carrier graph is O(n^(c-B)); when a stable exterior exists, B=0 forces the parent-genus root tree, whose Manin–Zograf constant cancels. Entirely unstable numerator graphs are negligible.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* For every fixed positive genus, n → ∞ implies g/n → 0. The joint WP cusp-dominated law therefore gives the asserted n-normalized L¹ limit also for g = 1.

Background links: {bpref "v5:eq:cusp-carrier-bound"}[v5:eq:cusp-carrier-bound]; {bpref "v5:eq:cusp-simple-bound"}[v5:eq:cusp-simple-bound]; {bpref "v5:prop:positive-nonsimple-second-moment"}[v5:prop:positive-nonsimple-second-moment]; {bpref "v5:prop:positive-short-waist-cutoff"}[v5:prop:positive-short-waist-cutoff].
:::

:::proof "v5:prop:cusp-fixed-positive-genus-orbital-law" (uses := "v5:claim:carrier-fixed-genus-exponent-identity, v5:claim:simple-logarithmic-repetition-bound, v5:claim:union-carrier-geometry, v5:lem:primitive-count, v5:prop:cusp-fixed-genus-convolution, v5:prop:stable-genus-rooted-integration-extension, v5:rev:lem:disjoint-carriers")

Combine the exponent identity c-1+alpha(g,1)-A=B, convolution bounds, rooted integration extension, leading root shifts and the same moment/cutoff argument.

:::

:::proposition "v5:eq:cusp-sphere-convolutions" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.SphereCap.actual_sphere_cap_product_source_uniform, WP.V5.SphereCap.actual_sphere_mixed_cap_source_uniform, WP.V5.SphereCap.actual_sphere_cap_product_asymptotic, WP.V5.SphereCap.actual_sphere_mixed_cap_asymptotic, WP.joint_sphere_cap_product_source_uniform, WP.joint_sphere_mixed_cap_source_uniform, WP.joint_sphere_cap_product_asymptotic, WP.joint_sphere_mixed_cap_asymptotic")
%%%
source := { document := "paper-v5", spans := #[{ page := "234", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-sphere-convolutions", citation := "U.5 — The two planar convolution identities", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 205, endLine := 213 } }] }
%%%

*U.5 — The two planar convolution identities.*

For bounded prescribed boundary lengths, (U.5) holds: a product of $`K_1` has the $`\Phi_0'` tail times the sum over its uniquely large component; a $`K_2\prod K_1` product has the $`\Phi_0''` tail times both K2 boundary factors and all critical K1 values.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* At revision b150dae55b the registered proofs and types passed the joint dependency check with standard axioms only. Explicit hypotheses and their realizations are reviewed separately. BOTH complete scalar sphere convolution formulas are proved for the literal actual WP boundary series, SAME Phi0 derivatives, original physical boundary factors and planarCapSeries at xCritical. Any fixed finite cap family and the ENTIRE bounded physical length box including zero faces are retained. The first asymptotic ratio has a nonempty family and its normalized-coefficient version handles the empty family correctly as0; the mixed ratio includes empty families. No actual fixed-genus orbital moment or L1 conclusion follows from this scalar formula alone.
:::

:::proof "v5:eq:cusp-sphere-convolutions" (uses := "v5:eq:positive-cap-series, v5:ext:fixed-genus, v5:ext:hide-thomas-bounded-boundaries")

Split convolutions into endpoint and middle portions; the middle of two K1 tails is O(j^-5/2 M^-3/2), while K2 has the slower j^-3/2 tail.

:::

:::proposition "v5:prop:cusp-sphere-orbital-law" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1, WP.V5.CuspComplete.wp_original_full_orbital_cusp_dominated_l1")
%%%
source := { document := "paper-v5", spans := #[{ page := "234", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Orbital concentration on punctured spheres", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 223, endLine := 245 } }] }
%%%

*Orbital concentration on punctured spheres.*

For $`g=0`, the n-normalized orbital statistic converges in L1 to $`\Omega_\infty`. A uniquely large planar complementary component gives the one-carrier limit; the K2 bridge gives the product second moment, while direct seams and intersecting/coincident pairs cost O(n). The simple side-exchange factor 1/2 is canceled by the two choices of large side.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The cusp-dominated orbital law applies with g identically zero. Its only ratio condition g/n → 0 is automatic, and the integral is normalized by n with the critical functional as limit.

Background links: {bpref "v5:prop:positive-ordered-slot-integration"}[v5:prop:positive-ordered-slot-integration]; {bpref "v5:prop:positive-short-waist-cutoff"}[v5:prop:positive-short-waist-cutoff]; {bpref "v5:prop:positive-union-carrier-bound"}[v5:prop:positive-union-carrier-bound].
:::

:::proof "v5:prop:cusp-sphere-orbital-law" (uses := "v5:claim:simple-logarithmic-repetition-bound, v5:claim:union-carrier-geometry, v5:eq:cusp-sphere-convolutions, v5:ext:mir-integration, v5:prop:stable-genus-rooted-integration-extension, v5:rev:lem:disjoint-carriers")

Use the two genus-zero convolution identities; retain ordered edges and every side-exchange symmetry, then remove short waists.

:::

:::proposition "v5:prop:low-energy-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.JointCompletion.actual_positive_cusp_spectra_and_uniform_low_tail, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail") (uses := "v5:eq:positive-spectral-characterization")
%%%
source := { document := "paper-v5", spans := #[{ page := "235", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:low-energy-tail", citation := "U.1 — A uniform low-energy tail", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 265, endLine := 280 } }] }
%%%

*U.1 — A uniform low-energy tail.*

The finite-surface square-root count (U.6) holds with an absolute t0, with constants and cusp thresholds allowed to depend on alpha0. It includes residual modes and multiplicities. Its limiting consequences are the closed-interval square-root bounds for $`\nu_\lambda/\lambda` and $`\nu_\infty`, hence no zero atom.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* A common positive cutoff precedes the choice of the genus to cusp ratio bound. The finite sample estimate and both limiting estimates use the same square root constant.
:::

:::proof "v5:prop:low-energy-tail" (uses := "v5:eq:low-energy-tail, v5:prop:limiting-low-energy-mass")

Separate the finite-surface geometry/intensity proof from the later limiting-measure consequence to keep the dependency graph acyclic.

:::

:::proposition "v5:eq:low-energy-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.JointCompletion.actual_positive_cusp_spectra_and_uniform_low_tail, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "235", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:low-energy-tail", citation := "U.6 — The finite-surface uniform low-energy expected count", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 268, endLine := 272 } }] }
%%%

*U.6 — The finite-surface uniform low-energy expected count.*

There exists $`t_0>0` such that for each $`\alpha_0>0` there are $`C_{\alpha_0},n_{\alpha_0}` with $`\mathbb E_{g,n}N_X^+(t)\le C_{\alpha_0}n\sqrt t` for all $`g\le\alpha_0n`, $`n\ge n_{\alpha_0}`, $`0<t\le t_0`. Multiplicities and residual modes are included.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* Both the real expectation and nonnegative integral count the positive spectrum with multiplicity through the closed upper threshold.
:::

:::proof "v5:eq:low-energy-tail" (uses := "v5:eq:inverse-collar-spectral-count, v5:prop:all-density-short-simple-intensity")

Average the independent inverse-collar spectral comparison using the short simple-curve intensity. This component does not use any limiting spectral measure.

:::

:::proposition "v5:prop:limiting-low-energy-mass" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.JointCompletion.actual_positive_cusp_spectra_and_uniform_low_tail, WP.V5.GenuineChildCut.actual_joint_cusp_spectrum_and_low_tail") (uses := "v5:def:cusp-endpoint-functional, v5:eq:positive-spectral-characterization")
%%%
source := { document := "paper-v5", spans := #[{ page := "235", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Square-root mass bounds and no zero atom for the limits", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 273, endLine := 279 } }] }
%%%

*Square-root mass bounds and no zero atom for the limits.*

For $`0<t\le t_0`, $`\lambda^{-1}\nu_\lambda([0,t])\le C_{\alpha_0}\sqrt t` whenever $`\lambda\ge1/\alpha_0`, and $`\nu_\infty([0,t])\le C_{\alpha_0}\sqrt t`. Hence these limiting measures have no atom at zero.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The finite-density and endpoint measures have no atom at zero. The closed prefix bounds include the zero threshold and scale the finite-density measure by the reciprocal density.
:::

:::proof "v5:prop:limiting-low-energy-mass" (uses := "v5:eq:cusp-dominated-L1, v5:eq:low-energy-tail, v5:eq:positive-density-L1, v5:ext:portmanteau")

Use only the spectral L1 components already constructed without this addendum, continuous cutoff tests, and the independent finite-surface expected count.

:::

:::proposition "v5:eq:bounded-geometry-low-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NetLowCount.bounded_geometry_positive_low_count")
%%%
source := { document := "paper-v5", spans := #[{ page := "235", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:bounded-geometry-low-count", citation := "U.7 — Low eigenvalue count on closed bounded-geometry surfaces", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 287, endLine := 289 } }] }
%%%

*U.7 — Low eigenvalue count on closed bounded-geometry surfaces.*

For every connected closed surface M with fixed two-sided curvature and injectivity-radius bounds, $`N_M^+(s)\le C\operatorname{area}(M)\sqrt s` for $`0<s\le s_0`, with constants depending only on those geometry bounds and no additive constant.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* At revision b150dae55b the registered proofs and types passed the joint dependency check with standard axioms only. Explicit hypotheses and their realizations are reviewed separately. The original U.7 bound holds on every actual compact connected smooth surface with the stated curvature and injectivity controls. One C and s0 precede the surface and s. Full positive PDE eigenspace multiplicity is finite and bounded by the physical area times C sqrt(s), with exact omission of the zero mode. Only the registered classical normal-coordinate local analysis and Green identity remain.
:::

:::proof "v5:eq:bounded-geometry-low-count" (uses := "v5:ext:local-sobolev-poincare, v5:ext:minmax, v5:prop:graph-cycle-low-count")

Discretize by fixed-radius local averages; compare to a bounded-degree connected net graph, then pull back to the doubled contour of a spanning tree and use exact cycle eigenvalues. This is proved in the paper, not supplied as a classical hypothesis.

:::

:::proposition "v5:prop:graph-cycle-low-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.graphPositiveEigenvalueCount, WP.Task2.CoefficientsWindows.graph_cycle_low_count")
%%%
source := { document := "paper-v5", spans := #[{ page := "235", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — A connected graph low-count bound without an additive constant", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 306, endLine := 319 } }] }
%%%

*A connected graph low-count bound without an additive constant.*

For every connected finite graph G with v vertices, $`N_G^+(u)\le C v\sqrt u` at small u. For v>=2 pull back a spanning-tree function to its closed contour cycle of length 2(v-1); the pullback is injective, has norm square $`\sum_x\deg_T(x)|f(x)|^2\ge\|f\|^2`, and energy at most 2E\_G(f). The two-vertex contour uses parallel edges; v=1 has no positive mode.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. All original public components are proved with unchanged full statements and parameters. The finite graph result uses the actual unweighted graph matrix and does not supply surface discretization. The iid sum preserves its exact old denotation by a full function equality; no new moment premises are added. Ordinary WP/source realizations and overall stage-one completion remain separate.
:::

:::proof "v5:prop:graph-cycle-low-count" (uses := "v5:ext:minmax")

Apply min–max to the whole subspace, exact cycle eigenvalues and connectedness to subtract exactly one zero eigenvalue.

:::

:::proposition "v5:prop:cusp-hardy-extension" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.CuspAngularNorm.actual_weak_cusp_radial_hardy, WP.V5.Spectral.FilledWeakArray.actual_original_weak_H1_extension, WP.V5.Spectral.GeneralNormalH1.exists_actual_normal_general_weak_H1_extension")
%%%
source := { document := "paper-v5", spans := #[{ page := "236", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The explicit cusp Hardy bound and filled-point extension", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 332, endLine := 351 } }] }
%%%

*The explicit cusp Hardy bound and filled-point extension.*

For almost every theta, $`\int_0^\infty b^2|f(u,\theta)|^2/(1+bu)^2du\le2b|f(0,\theta)|^2+8\int_0^\infty|\partial_uf|^2du`. Exponentially decaying new density makes the extended L2 mass finite; finite-energy functions extend across the filled point using logarithmic cutoffs.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The radial weak Hardy bound keeps the constants 2b and 8 on almost every ray. The filled-surface extension preserves energy and supplies the mass control for general finite-energy weak derivatives.
:::

:::proof "v5:prop:cusp-hardy-extension" (uses := "v5:ext:local-sobolev-poincare, v5:ext:sobolev-gluing-conformal")

Prove the displayed one-dimensional weighted inequality and use zero H1 capacity of a point; source gives the cutoff argument outline, requiring an actual Sobolev realization.

:::

:::proposition "v5:eq:cusp-regularization-norm" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.GeneralNormalH1.exists_actual_normal_general_weak_H1_extension")
%%%
source := { document := "paper-v5", spans := #[{ page := "236", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-regularization-norm", citation := "U.8 — Uniform L2 norm comparison after cusp filling", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 345, endLine := 347 } }] }
%%%

*U.8 — Uniform L2 norm comparison after cusp filling.*

Every $`f\in H^1(X)` extends to the filled surface $`M(X)` with unchanged Dirichlet energy and $`\|f\|_X^2\le c_0\|f\|_M^2+c_1E_X(f)`, where c0,c1 are absolute construction constants.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The general weak extension controls the old squared norm by nine times the filled squared norm plus eight times the original gradient energy. Both constants are independent of the marked cusp and of the function.
:::

:::proof "v5:eq:cusp-regularization-norm" (uses := "v5:def:conformal-collar-inflation, v5:def:conformal-cusp-cap, v5:ext:local-sobolev-poincare, v5:prop:cusp-hardy-extension")

Apply the explicit cusp Hardy inequality, trace control on disjoint fixed exterior annuli, conformal energy invariance and removable zero-capacity points.

:::

:::proposition "v5:eq:inverse-collar-spectral-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.InverseCollarClean.actual_full_inverse_collar_chain_clean, WP.V5.Spectral.InverseCollarClean.source_full_inverse_collar_chain_clean")
%%%
source := { document := "paper-v5", spans := #[{ page := "236", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:inverse-collar-spectral-count", citation := "U.9 — The deterministic inverse-short-collar spectral count", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 355, endLine := 358 } }] }
%%%

*U.9 — The deterministic inverse-short-collar spectral count.*

For sufficiently small t, $`N_X^+(t)\le N_M^+(2c_0t)\le C(g+n+Z_\delta(X))\sqrt t`, where $`Z_\delta=\sum_{\gamma\ \mathrm{simple},\ell_\gamma\le\delta}\ell_\gamma^{-1}`. The low subspace is finite dimensional since $`t<1/4`; residual modes are included.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The source and declaration links were checked. Full verification of the registered proofs and their geometric or analytic inputs is pending. The full original inverse-collar count chain is conditionally proved on the SAME actual finite hyperbolic quotient and its actual filled compact metric. ONE K,t0 precedes ALL stable genera and cusp counts, ALL samples, roots and 0<t<=t0, with t0<1/4 and t0<=1/16. Both full-multiplicity positive prefix counts are proved finite before toReal or toNat. The original cuspidal plus residual count at t is at most the SAME filled PDE count at 2\*c0\*t=18\*t, which is at most K\*(g+n+Z\_delta)\*sqrt(t). The physical simple short-geodesic inverse-length sum is identified internally; the genuine constant is included before exactly one dimension is removed. The closed zero-cusp case is retained. The intrinsic public PDE-count definition is definitionally the original metric count; no metric or pointed-choice data enter the public theorem types. The actual global injectivity bound and all comparison estimates are supplied internally, with c0=9 and c1=8. The generic compact weak-H1 minmax theorem remains a precisely cited classical external dependency, together with the existing normal inputs. Their common actual moduli instance is not constructed. This proves the displayed count equation; the separate general-H1 filling statement, random Cheeger input and remaining Stage1 results stay unfinished. Stage2 is paused.
:::

:::proof "v5:eq:inverse-collar-spectral-count" (uses := "v5:def:conformal-collar-inflation, v5:def:conformal-cusp-cap, v5:eq:bounded-geometry-low-count, v5:eq:cusp-regularization-norm, v5:ext:minmax")

Apply the norm comparison and min–max to the entire low subspace, then the closed bounded-geometry count and filled area bound.

:::

:::proposition "v5:prop:all-density-short-simple-intensity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.SmallWaist.original_all_density_short_waist_removal, WP.V5.Spectral.SimpleOneEdge.actual_wp_simple_length_lintegral_complementary, WP.V5.Spectral.AllGenusShort.originalSingleCutDensity_interval, WP.V5.Spectral.AllGenusShort.original_all_density_short_simple_intensity, WP.V5.GenuineChildCut.actual_joint_simple_density, WP.V5.GenuineChildCut.actual_joint_short_simple_intensity, WP.V5.GenuineChildCut.actual_joint_short_waist_removal, WP.V5.GenuineChildCut.actual_joint_inverse_layers")
%%%
source := { document := "paper-v5", spans := #[{ page := "236", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform all-topology short simple-curve intensity", text := some { path := "source/arxiv-v5/appO-cusp-dominated-orbits.tex", startLine := 362, endLine := 390 } }] }
%%%

*Uniform all-topology short simple-curve intensity.*

For each alpha0>0 and one fixed small delta0, for sufficiently large n and $`g\le\alpha_0n`, $`\mathbb E C_X(s)\le C_{\alpha_0}ns^2` for $`0<s\le\delta_0`, and $`\mathbb E Z_\delta\le C_{\alpha_0}n\delta`. In the exact simple integration formula the complementary factor satisfies $`R(0)\le R(L)\le e^LR(0)` and $`R(0)\le C_{\alpha_0}n`. All separating and nonseparating topologies are included.

*Parameters and scope.* n tends to infinity, g=o(n), including fixed positive genus and zero For diverging genus: parent saddle x\_g, epsilon=1-x\_g/xc For low-energy bounds: alpha0>0 arbitrary, g<=alpha0\*n, n>=n\_alpha0, 0<t<=t0

*Formalization boundary.* The actual simple length measure gives the cumulative count estimate on the whole short interval. Integrating its inverse-length layers yields the stated expectation identity and the uniform bound C n δ.
:::

:::proof "v5:prop:all-density-short-simple-intensity" (uses := "v5:ext:boundary-volume-majorant, v5:ext:mir-integration, v5:prop:cusp-diverging-genus-orbital-law, v5:prop:cusp-fixed-positive-genus-orbital-law, v5:prop:cusp-sphere-orbital-law, v5:prop:positive-short-waist-cutoff")

A fixed nonnegative orbital test first bounds C\_X(delta0) by O(n); positive boundary coefficients and the exponential volume bound control the density down to zero; layer cake controls inverse lengths.

:::

:::proposition "v5:eq:fixed-energy-count-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.critical_actual_expected_count_of_native_bruin, WP.V5.Spectral.NormalSourceMean.sublinear_actual_compact_low_count_of_native_bruin, WP.V5.Spectral.NormalSourceMean.sublinear_actual_compact_low_count, WP.V5.Spectral.NormalSourceMean.joint_sublinear_actual_compact_low_count") (uses := "v5:def:huang-multiplier, v5:def:huang-positive-trace, v5:def:low-spectrum, v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "237", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-count-bound", citation := "V.1 — Sublinear local spectral expected-count bound", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 94, endLine := 96 } }] }
%%%

*V.1 — Sublinear local spectral expected-count bound.*

For every fixed $`\varepsilon\in(0,1/4)`, $`\mathbb E N_X(1/4-\varepsilon)\le C_\varepsilon D`, $`D=(n+1)^2/g\sim d_g`, throughout $`\sqrt g\ll n\ll g`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The original spectral count below one quarter minus epsilon satisfies the sublinear bound with a constant independent of the cusp count. The earlier critical count controls apply on the same geometry.
:::

:::proof "v5:eq:fixed-energy-count-bound" (uses := "v5:prop:sublinear-polynomial, v5:rev:lem-huang-detector, v5:rev:lem-huang-trace, v5:rev:lem:huang-deterministic, v5:rev:lem:huang-retained-mass, v5:rev:lem:huang-trace")

Use Q=ceil(K\_epsilon log(g/(n+1))) in the binomial detector and compressed trace. Remove the constant mode before using positivity and retain the exact leading orbital cancellation.

:::

:::proposition "v5:eq:fixed-energy-mean" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.canonical_fixed_energy_expected_spectrum, WP.V5.Stage1.FixedEnergy.joint_canonical_fixed_energy_expected_spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "238", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-mean", citation := "V.2 — The sublinear limiting expected spectral measure", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 129, endLine := 132 } }] }
%%%

*V.2 — The sublinear limiting expected spectral measure.*

$`d_g^{-1}\mathbb E\Xi_X\to\nu_*` vaguely on $`[0,1/4)` when $`\sqrt g\ll n\ll g`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* For every compact test and both density restrictions the normalized expectation converges to integration against the fixed-energy model measure.

Background links: {bpref "v5:prop:critical-mean"}[v5:prop:critical-mean].
:::

:::proof "v5:eq:fixed-energy-mean" (uses := "v5:claim:compact-spectrum-smooth-majorant-transfer, v5:eq:fixed-energy-count-bound, v5:prop:critical-identification, v5:prop:sublinear-polynomial, v5:rev:lem:huang-first-moment, v5:rev:lem:huang-retained-mass, v5:rev:lem:huang-trace")

Use smooth Chebyshev approximation at the power degree floor(tau^theta0), not a logarithmic degree. The W2/2 term survives, critical identification gives nu\*, and a smooth majorant handles zero after removing the constant.

:::

:::proposition "v5:eq:fixed-energy-pants-LLN" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.canonical_fixed_energy_pants_L2, WP.V5.Stage1.FixedEnergy.joint_canonical_fixed_energy_pants_L2")
%%%
source := { document := "paper-v5", spans := #[{ page := "238", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-pants-LLN", citation := "V.3 — The two-cusp-pants energy-count law of large numbers", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 159, endLine := 161 } }] }
%%%

*V.3 — The two-cusp-pants energy-count law of large numbers.*

For every continuity threshold $`t<1/4`, $`Z_X(t)/d_g\to\nu_*([0,t])` in L2, where $`Z_X(t)` counts two-cusp-pants waists s with $`\beta(s)\le t`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The normalized pants count converges in mean square for each initial interval in the low-energy range. The same estimate supplies eventual square integrability.

Background links: {bpref "v5:lem:critical-complex"}[v5:lem:critical-complex].
:::

:::proof "v5:eq:fixed-energy-pants-LLN" (uses := "v5:claim:critical-recording-domination, v5:claim:cusped-tuple-intersection-bound, v5:claim:volume-ratio-limits, v5:eq:sublinear-fixed-carrier, v5:ext:mir-integration, v5:lem:funnel-long-waist, v5:lem:primitive-count, v5:prop:bounded-boundaries")

Compute one-pants and disjoint ordered two-pants means with boundary factorization; intersecting pairs have o(d\_g) expected count by fixed-carrier complexity, and the diagonal has O(d\_g).

:::

:::proposition "v5:prop:fixed-energy-isolation-deletion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.original_pants_first_collision_sharp_cut, WP.V5.Stage1.FixedEnergy.coarsened_pants_collision_profile, WP.V5.Stage1.FixedEnergy.original_fixed_window_pants_isolation, WP.V5.Stage1.FixedEnergy.fixed_window_pants_deletion_majorant_measurable, WP.V5.Stage1.FixedEnergy.sublinear_fixed_window_pants_deletion_majorant_isLittleO, WP.V5.Stage1.FixedEnergy.joint_collision_planar_cut, WP.V5.Stage1.FixedEnergy.joint_window_labels_agree, WP.V5.Stage1.FixedEnergy.joint_window_isolation, WP.V5.Stage1.FixedEnergy.joint_window_deletion_measurable, WP.V5.Stage1.FixedEnergy.joint_window_deletion_cost")
%%%
source := { document := "paper-v5", spans := #[{ page := "238", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Expected-count removal of nonisolated funnel models", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 166, endLine := 183 } }] }
%%%

*Expected-count removal of nonisolated funnel models.*

For fixed $`0<d<S` and fixed funnel radius R, delete pants in expected number $`o(d_g)` so their radius-R extensions are embedded and pairwise disjoint. Returns and collisions produce marked cuts of complexity at least two and total cut length at most $`4S+8R+1`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* For every candidate family the retained selection has jointly injective neighborhoods. The original crossing and sharp collision budget is measurable with labels from the WP source. Its integral is eventually finite and little-o of the squared cusp count divided by genus on each sublinear sequence.

Background links: {bpref "v5:lem:critical-complex"}[v5:lem:critical-complex]; {bpref "v5:lem:critical-funnels"}[v5:lem:critical-funnels].
:::

:::proof "v5:prop:fixed-energy-isolation-deletion" (uses := "v5:claim:critical-recording-domination, v5:claim:cusped-tuple-intersection-bound, v5:claim:funnel-collision-witness, v5:eq:sublinear-fixed-carrier, v5:lem:primitive-count")

Use the critical funnel return-arc construction and sublinear fixed-carrier estimate; the primitive bound controls how many original pants yield each marked cut, independent of arc multiplicity.

:::

:::proposition "v5:claim:fixed-energy-compact-trial-states" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.NativePantsBoundaryPeriod.source_uniform_original_pants_leaf_trials, WP.V5.Stage1.FixedEnergy.source_uniform_isolated_pants_lower_count, WP.V5.Stage1.FixedEnergy.budgeted_isolated_pants_lower_count, WP.V5.Stage1.NativePantsBoundaryPeriod.joint_source_uniform_original_pants_leaf_trials, WP.V5.Stage1.FixedEnergy.joint_source_uniform_isolated_pants_lower_count")
%%%
source := { document := "paper-v5", spans := #[{ page := "238", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform compact funnel trial states for fixed-window lower bounds", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 185, endLine := 191 } }] }
%%%

*Uniform compact funnel trial states for fixed-window lower bounds.*

Fix a continuity threshold t<1/4, eta>0, and a compact waist interval \[d,S\] with d>0. Funnel models with $`\beta(s)\le t-\eta` have normalized compactly supported form-domain trial states of Rayleigh quotient at most $`t-\eta/2`, whose supports have one common finite funnel radius and bounded cusp height. If their model neighborhoods embed disjointly in X, the transplanted supports are disjoint.

*Parameters and scope.* Fixed 0<d<S, eta>0 and t<1/4 The selected models have beta(s)<=t-eta and are eventually embedded disjointly by the separate deletion bound

*Formalization boundary.* The compact trial states use the actual marked pants and a common support radius. The original buffered inequality counts at least the number of isolated pants less one positive state, accounting for the constant mode.
:::

:::proof "v5:claim:fixed-energy-compact-trial-states" (uses := "v5:claim:funnel-model-spectrum, v5:def:funnel-model")

Approximate each model ground state in H1 by a smooth compactly supported function, transport to neighboring marked metrics and use continuity of beta, norm and energy; a finite cover of \[d,S\] supplies uniform support bounds. This uses the deterministic construction of source14f78–86, not its finite-c probability statement.

:::

:::proposition "v5:eq:fixed-energy-count-matching" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.FixedEnergy.literal_fixed_energy_pants_spectrum_L1, WP.V5.Stage1.FixedEnergy.joint_literal_fixed_energy_pants_spectrum_L1")
%%%
source := { document := "paper-v5", spans := #[{ page := "239", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:fixed-energy-count-matching", citation := "V.4 — The actual spectrum matches isolated pants counts", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 205, endLine := 207 } }] }
%%%

*V.4 — The actual spectrum matches isolated pants counts.*

For every continuity threshold $`t<1/4`, $`\mathbb E|N_X(t)-Z_X(t)|/d_g\to0`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The WP mean of the absolute difference between the normalized sharp positive-spectrum count and the normalized pants count vanishes at every low-energy threshold.

Background links: {bpref "v5:aux:fixed-window-transfers"}[v5:aux:fixed-window-transfers].
:::

:::proof "v5:eq:fixed-energy-count-matching" (uses := "v5:claim:fixed-energy-compact-trial-states, v5:eq:fixed-energy-mean, v5:eq:fixed-energy-pants-LLN, v5:ext:minmax, v5:prop:fixed-energy-isolation-deletion")

Delete o(d\_g) pants in expected number to obtain disjoint fixed-radius funnel trials, allow loss of the global constant, then match means and let waist and energy cutoffs vanish.

:::

:::proposition "v5:eq:positive-trace-first-moment" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.PositiveBudgets.compact_positive_trace_first_moment, WP.V5.Spectral.PositiveBudgets.compact_positive_trace_first_moment_of_support, WP.V5.GenuineChildCut.actual_joint_wp_positive_trace_first_moment")
%%%
source := { document := "paper-v5", spans := #[{ page := "239", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-trace-first-moment", citation := "V.5 — The fixed-multiplier positive trace moment at positive density", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 255, endLine := 257 } }] }
%%%

*V.5 — The fixed-multiplier positive trace moment at positive density.*

For every compact density interval $`K\subset(0,\infty)`, for all sufficiently large g and every $`Q\ge1`, $`\mathbb E\tau_{X,Q}(z)\le C_Kg(1+Q)` when $`n/g\in K`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The marked bordered family supplies the native integrals on the same WP source. Every positive support radius works, with a common constant for the compact density set and every degree at least one.
:::

:::proof "v5:eq:positive-trace-first-moment" (uses := "v5:prop:positive-short-waist-cutoff, v5:rev:lem:huang-deterministic, v5:rev:lem:huang-trace")

Insert the fixed-support orbital first-moment bound into the exact common-truncation trace; this replaces the inapplicable genus-restricted Huang first-moment lemma.

:::

:::proposition "v5:eq:positive-local-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.PositiveBudgets.compact_actual_positive_local_count, WP.V5.Spectral.PositiveBudgets.compact_actual_positive_local_count_closed, WP.V5.Spectral.PositiveBudgets.compact_actual_positive_local_count_borel, WP.V5.GenuineChildCut.actual_joint_wp_positive_local_count")
%%%
source := { document := "paper-v5", spans := #[{ page := "239", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-local-count", citation := "V.6 — Local expected spectral counts at positive density", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 264, endLine := 266 } }] }
%%%

*V.6 — Local expected spectral counts at positive density.*

For every compact positive density interval K and $`t<1/4`, $`\mathbb E N_X(t)\le C_{K,t}g` for sufficiently large g and $`n/g\in K`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* On the canonical WP family the deck group gives Borel spectral counts. The total small spectrum bounds each positive prefix, with one constant for all thresholds below one quarter on each compact density interval.
:::

:::proof "v5:eq:positive-local-count" (uses := "v5:eq:positive-trace-first-moment, v5:rev:lem:huang-retained-mass")

Choose one fixed Q0 ensuring retained eigenfunction mass at least 1/2; positivity and the base trace first moment give the count.

:::

:::proposition "v5:eq:positive-transfer-error" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.PositiveTransferError.compact_actual_spectral_transfer_error, WP.V5.GenuineChildCut.actual_positive_transfer, WP.V5.GenuineChildCut.actual_positive_transfer_arbitrary, WP.V5.GenuineChildCut.actual_positive_transfer_uniform")
%%%
source := { document := "paper-v5", spans := #[{ page := "239", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-transfer-error", citation := "V.7 — The fixed-degree positive-density transfer error", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 285, endLine := 291 } }] }
%%%

*V.7 — The fixed-degree positive-density transfer error.*

For a fixed smooth multiplier test psi and approximants $`p_Q=zr_Q`, with uniform approximation error e\_Q, (V.7) bounds the limsup mean absolute discrepancy from $`\Omega_\lambda(H_{p_Q})` by $`C_{K,\psi}((1+Q^2)e_Q+e^{-c_\psi Q})`. Q is fixed before the genus limit; constants are uniform on compact density K.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The positive test statistic uses the original eigenvalues. The bound holds at every positive support radius, uniformly for every polynomial of the stated degree and approximation error, with the degree fixed before the genus limit. Increasing the degree bound while retaining the same polynomial and support fixes the exponential rate at one for every compact density set.
:::

:::proof "v5:eq:positive-transfer-error" (uses := "v5:eq:positive-local-count, v5:eq:positive-orbital-L1, v5:eq:positive-trace-first-moment, v5:rev:lem:huang-deterministic, v5:rev:lem:huang-retained-mass, v5:rev:lem:huang-trace")

Use positivity for polynomial approximation, deterministic identity/parabolic bounds, exact removal of the constant, retained mass and the local expected count.

:::

:::proposition "v5:eq:positive-spectral-characterization" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.AmbientPositive.actual_positive_density_with_characterization, WP.V5.Spectral.AmbientPositive.ambient_characterization_determines_family, WP.V5.GenuineChildCut.actual_positive_density_characterization, WP.V5.GenuineChildCut.actual_positive_density_unique, WP.V5.GenuineChildCut.actual_positive_density_all_approximations") (uses := "v5:def:huang-multiplier, v5:def:low-spectrum, v5:eq:positive-orbital-functional")
%%%
source := { document := "paper-v5", spans := #[{ page := "240", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:positive-spectral-characterization", citation := "V.8 — Construction and unique multiplier characterization of the spectral limit", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 303, endLine := 306 } }] }
%%%

*V.8 — Construction and unique multiplier characterization of the spectral limit.*

There is a unique Radon measure with $`\int\psi(f(i\sqrt{1/4-E}))\,d\nu_\lambda(E)=\lim_{Q\to\infty}\Omega_\lambda(H_{p_Q})`. The right side is independent of the admissible multiplier and approximants; lambda dependence is vaguely continuous.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* For each admissible multiplier and each positive support radius the orbital limits agree with the same actual family. A fourth order error bound suffices, hence the result applies to every rapidly decreasing error sequence in the paper.
:::

:::proof "v5:eq:positive-spectral-characterization" (uses := "v5:eq:positive-local-count, v5:eq:positive-transfer-error, v5:ext:riesz-representation, v5:prop:positive-functional-finite-continuous")

The transfer error makes the sequence Cauchy, positive and locally bounded. The energy-multiplier map is a smooth diffeomorphism away from 1/4; extend tests past zero and use Riesz representation.

:::

:::proposition "v5:eq:cusp-dominated-transfer" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.AmbientFiniteQ.actual_cusp_spectral_transfer_limsup, WP.V5.AmbientFiniteQ.actual_closed_operator_cusp_spectral_transfer_limsup, WP.V5.GenuineChildCut.actual_cusp_transfer_arbitrary")
%%%
source := { document := "paper-v5", spans := #[{ page := "240", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:cusp-dominated-transfer", citation := "V.9 — The fixed-degree cusp-dominated transfer error", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 348, endLine := 354 } }] }
%%%

*V.9 — The fixed-degree cusp-dominated transfer error.*

For every fixed smooth multiplier test psi, the n-normalized discrepancy from $`\Omega_\infty(H_{p_Q})` has limsup bounded by $`C_\psi((1+Q^2)e_Q+e^{-c_\psi Q})` along every $`g=o(n)`. The constant eigenfunction contributes O(1/n) and is excluded.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* On the cusp dominated filter the actual multiplier statistic is normalized by the cusp count. Every approximant at each fixed degree has the transfer estimate with a common exponential rate.

Background links: {bpref "v5:eq:positive-transfer-error"}[v5:eq:positive-transfer-error].
:::

:::proof "v5:eq:cusp-dominated-transfer" (uses := "v5:eq:cusp-dominated-orbital-L1, v5:rev:lem:huang-deterministic, v5:rev:lem:huang-retained-mass, v5:rev:lem:huang-trace")

Repeat the positive-density proof with area O(n), fixed orbital first moment O(n), the same cusp-uniform trace and retained-mass bounds, taking n first and then Q.

:::

:::proposition "v5:prop:regularized-thick-primitive-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.OrbitalGaussian.actual_oriented_counts_at_margulis_radius, WP.V5.Stage1.OrbitalGaussian.actual_oriented_short_core_heat_tail_at, WP.V5.Stage1.OrbitalGaussian.mem_actualOrientedNoncoreRepetitionsAt, WP.V5.Stage1.OrbitalGaussian.actual_oriented_primitive_repetition_and_core_counts, WP.V5.Stage1.OrbitalGaussian.mem_actualOrientedShortPrimitives, WP.V5.Stage1.OrbitalGaussian.mem_actualOrientedNoncoreRepetitions, WP.V5.Stage1.OrbitalGaussian.actual_short_core_heat_tail, WP.V5.Stage1.OrbitalGaussian.actual_orbital_heat_gaussian_tail, WP.V5.Stage1.OrbitalGaussian.orbital_unit_bin, WP.V5.Stage1.OrbitalGaussian.short_core_integral_comparison") (uses := "v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "241", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Thick-part primitive and repetition counting", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 392, endLine := 423 } }] }
%%%

*Thick-part primitive and repetition counting.*

For fixed sufficiently small Margulis radius d, oriented primitive geodesics other than d-thin cores with length at most B are at most $`C_d\operatorname{area}(X)e^B`; their repetitions up to B cost at most $`C_d(1+B)`. There are at most C area(X) short cores, whose repetitions above B satisfy the uniform Gaussian-integral bound in the source.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. For every fixed sufficiently small positive Margulis radius the exact original oriented catalogues give the required noncore primitive and repetition counts. The linear-area short-core count and uniform compact-heat Gaussian-integral tail use the same actual oriented short cores and all positive repetitions. All proofs have only standard axioms on the original discrete torsion-free complete finite-area quotient.
:::

:::proof "v5:prop:regularized-thick-primitive-count" (uses := "v5:ext:collar")

Use a separated thick-part net, based covering-group loops, hyperbolic ball packing and the explicit short-core sum. This packing combination is a paper proof.

:::

:::proposition "v5:eq:regularized-orbital-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.OrbitalGaussian.actualHeatOrbitalTail, WP.V5.Stage1.OrbitalGaussian.actual_orbital_heat_gaussian_tail, WP.V5.Stage1.OrbitalGaussian.regularized_orbital_tail, WP.Geometry.ActualOrientedPrimitive.oriented_heat_tail, WP.Geometry.ActualOrientedPrimitive.oriented_orbital_eq_unoriented")
%%%
source := { document := "paper-v5", spans := #[{ page := "241", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-orbital-tail", citation := "V.10 — A Gaussian repetition-length tail with no systole hypothesis", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 427, endLine := 430 } }] }
%%%

*V.10 — A Gaussian repetition-length tail with no systole hypothesis.*

For every compact $`K\subset\{\operatorname{Re}z>0\}` and smooth cutoff chi\_B of repetition length, $`\sup_{z\in K}|\mathcal O_X((1-\chi_B)G_z)|\le C_K\operatorname{area}(X)e^{-c'_KB^2+C_KB}`. This is uniform over all finite-area hyperbolic surfaces, including arbitrarily short core geodesics.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The literal full unoriented primitive-times-positive-repetition sum on every actual complete finite-area free discrete SL quotient satisfies the source complex-heat Gaussian length-tail bound uniformly on each compact subset of Re(z)>0. Constants are chosen before all groups, everyB>=2 and every admissible cutoff; arbitrarily short core geodesics and their long repetitions are included, the systole is not bounded below. Absolute summability is proved; the cutoff acts on repetition length. The stronger exp(-cB^2) bound yields the exact source exp(-cB^2+CB) bound, including empty compact K. The complete theorem depends only on propext/Classical.choice/Quot.sound, with no external mathematical input or interface containing the desired estimate. This does not bound all short-orbit heat/variation uniformly by area and proves no WP limit. The genuine oriented-axis quotient, exact two-point fibers and oriented/unoriented absolute series dictionary are now also proved, so the source oriented convention is identified by a theorem, not just a counting comment. See audit/v5/spectral21/Accepted/current-validation.json.
:::

:::proof "v5:eq:regularized-orbital-tail" (uses := "v5:eq:regularized-heat-functions, v5:prop:regularized-thick-primitive-count")

Pack based loops in the thick part; bound long repetitions of short cores by an integral uniform as their length tends to zero.

:::

:::proposition "v5:prop:regularized-heat-convergence" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_wp_regularized_spectral_heat_L1, WP.V5.Stage1.RegularizedHeat.canonical_wp_regularized_heat_compact_L1, WP.V5.Stage1.RegularizedHeat.canonical_wp_regularized_heat_derivative_compact_L1, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_regularized_spectral_heat_L1, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_regularized_heat_compact_L1, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_regularized_heat_derivative_compact_L1")
%%%
source := { document := "paper-v5", spans := #[{ page := "241", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Construction of the limiting holomorphic heat transform", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 435, endLine := 476 } }] }
%%%

*Construction of the limiting holomorphic heat transform.*

Along $`n\to\infty,g/n\to\theta\in[0,\infty)`, the n-normalized heat trace converges pointwise in L1 to $`2\pi(1+2\theta)k_{\mathbb H}(z)+\mathcal G_\theta(G_z)`. Convergence is locally uniform in expected sup norm for every fixed derivative and compact complex-time set; the limit is continuous in theta on compact parameter intervals.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The regularized spectral heat converges in mean pointwise and on compact subsets of the right half-plane. The same source also supplies all derivative orders.
:::

:::proof "v5:prop:regularized-heat-convergence" (uses := "v5:eq:cusp-dominated-orbital-L1, v5:eq:positive-orbital-L1, v5:eq:regularized-exact-heat, v5:eq:regularized-orbital-tail, v5:ext:gauss-bonnet, v5:prop:cusp-diverging-genus-orbital-law, v5:prop:positive-short-waist-cutoff")

First cut repetition length, apply fixed-support orbital L1 limits, then remove the cutoff with the deterministic area tail. A common nonnegative short-length test supplies contour domination; Cauchy formula supplies uniform derivatives.

:::

:::proposition "v5:prop:scattering-pole-order-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount.revised_scattering_pole_order_and_count, WP.V5.Stage1.RegularizedHeat.WeightedJordan.joint_actual_scattering_and_intrinsic_heat")
%%%
source := { document := "paper-v5-author-V4-2026-12-01", spans := #[{ page := "243", pdf := some { path := "source/paper-v5-author-V4-2026-12-01.pdf" }, citation := "Source convention or proof step — Residual determinant poles are bounded by residual eigenspaces [author PDF revision; no new TeX]" }] }
%%%

*Residual determinant poles are bounded by residual eigenspaces.*

Let $`M_X` count the actual poles of the scattering determinant $`\phi_X=\det\Phi_X` in $`(1/2,1]` with their orders. Each actual determinant pole has order at most the rank of the scattering-matrix residue, hence at most the corresponding residual eigenspace dimension. At $`s=1` the constant eigenfunction gives a rank-one matrix residue. The determinant contributes one if it has a pole there and zero otherwise. Then $`M_X\le 2g+n-2`.

*Source revision.* The primary source is the author-supplied corrected PDF. No new author TeX was supplied; original TeX ranges remain historical evidence in the audit register.

*Parameters and scope.* Finite-area hyperbolic surface X of genus g with n cusps, in the width-one scattering normalization. M\_X counts the actual scalar determinant poles in (1/2,1\], each with its order. The rank-one constant-mode residue is a matrix statement.

*Formalization boundary.* The author revision on physical page 243 counts determinant poles with their orders. The residue rank bounds each order, the endpoint contributes one only if it is a pole, and the total is at most 2g+n−2. The theorem uses the Eisenstein family obtained on the given finite-area surface.
:::

:::proof "v5:prop:scattering-pole-order-bound" (uses := "v5:ext:otal-rosas-small-count, v5:ext:scattering-residual-data")

Apply the classical simple matrix poles and the Fourier-coefficient Gram residue formula. Choose a constant basis adapted to the residue image and use row multilinearity to bound actual determinant orders. Bound their sum by the Otal–Rosas small-eigenvalue count.

:::

:::proposition "v5:eq:regularized-variation" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.WeightedJordan.uniform_actual_intrinsic_jordan_heat_v12, WP.V5.Stage1.RegularizedHeat.WeightedJordan.joint_actual_scattering_and_intrinsic_heat")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-variation", citation := "V.12 — Uniform heat-weighted signed total variation", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 513, endLine := 517 } }] }
%%%

*V.12 — Uniform heat-weighted signed total variation.*

For every $`t>0`, $`\int e^{-tE}\,d\mathfrak m_X^-\le C_t(g+n)` and $`n^{-1}\int e^{-tE}\,d|\mathfrak m_X|\le\mathcal R_X(t)/n+C_t(1+g/n)`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The same Eisenstein family gives the signed measure and its unique mutually singular Jordan pair. The negative heat mass is bounded by C\_t(g+n). For positive cusp count the total variation bound has the printed normalization by n and the heat term with the same spectral data.
:::

:::proof "v5:eq:regularized-variation" (uses := "v5:eq:regularized-measure, v5:eq:regularized-negative-phase, v5:prop:scattering-pole-order-bound")

Bound residual determinant pole orders by eigenspace dimensions, then by Otal–Rosas; each negative pole kernel has integral 2pi, the threshold atom is at least -n/2 and the digamma part has O\_t(n) absolute mass.

:::

:::proposition "v5:prop:regularized-signed-measure-construction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_full_regularized_spectral_law, WP.V5.Stage1.RegularizedHeat.joint_canonical_full_regularized_spectral_law")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Recovering continuous tests from signed heat moments", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 523, endLine := 559 } }] }
%%%

*Recovering continuous tests from signed heat moments.*

Push $`e^{-t_0E}\mathfrak m_X/n` under $`u=e^{-E}` to \[0,1\]. Uniform expected total variation and L1 convergence of all integer moments produce a unique finite signed limit. Its u=0 mass vanishes; pulling back defines a signed Radon measure on \[0,infinity), independent of t0, with L1 convergence for every compact continuous test, the stated complex heat transform, and vague parameter continuity.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The joint spectral law supplies a continuous family of locally finite signed Radon measures with a positive difference representation. Both heat pairings converge absolutely and their difference is the regularized limit.
:::

:::proof "v5:prop:regularized-signed-measure-construction" (uses := "v5:eq:cusp-dominated-L1, v5:eq:positive-density-L1, v5:eq:regularized-energy-tail, v5:eq:regularized-variation, v5:ext:riesz-representation, v5:ext:stone-weierstrass, v5:prop:regularized-heat-convergence")

Apply uniform polynomial approximation and signed Riesz representation; the exponential energy tail excludes the compactification point. Identify the low-energy restriction using the independently constructed positive measures.

:::

:::proposition "v5:eq:regularized-energy-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_expected_intrinsic_variation_tail, WP.V5.Stage1.RegularizedHeat.actual_wp_intrinsic_variation_tail_measurable, WP.V5.Stage1.RegularizedHeat.joint_intrinsic_variation_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "242", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:regularized-energy-tail", citation := "V.13 — Uniform integrable energy tail for the signed measure", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 539, endLine := 544 } }] }
%%%

*V.13 — Uniform integrable energy tail for the signed measure.*

For each $`t_0>0`, $`\mathbb E n^{-1}\int_{[B,\infty)}e^{-t_0E}\,d|\mathfrak m_X|\le C_{t_0}e^{-t_0B/2}` along the large-cusp regime.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The actual finite-area quotients supply one identified Eisenstein family. For the same normalized intrinsic variation, both tails are integrable and the expected closed-energy tail is bounded first by the full half-time mean times the exponential, then by a constant times that exponential, uniformly in the threshold.
:::

:::proof "v5:eq:regularized-energy-tail" (uses := "v5:eq:regularized-variation, v5:prop:regularized-heat-convergence")

Factor off exp(-t0 B/2) and use the expected heat-weighted variation at t0/2. The pushed finite signed limit has no mass at u=0.

:::

:::proposition "v5:eq:determinant-small-time" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_small_time_with_time_integrability, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_small_time, WP.V5.Stage1.RegularizedHeat.actual_wp_small_time_orbital_mean, WP.V5.GenuineChildCut.actual_joint_heat_real, WP.V5.GenuineChildCut.actual_joint_small_time_orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "243", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:determinant-small-time", citation := "V.14 — The averaged orbital heat bound at small times", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 616, endLine := 621 } }] }
%%%

*V.14 — The averaged orbital heat bound at small times.*

For each fixed alpha0 and all sufficiently large n with $`g\le\alpha_0n`, $`n^{-1}\mathbb E\mathcal B_X(t)\le C_{\alpha_0}\sqrt t` for $`0<t\le1`; consequently $`\mathbb E\int_0^\varepsilon\mathcal B_X(t)\,dt/(nt)\le C_{\alpha_0}\sqrt\varepsilon`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The realized orbital heat integral has the uniform square-root bound after division by the number of cusps. Integration in time with weight 1/t yields the second estimate, with time integrability included.
:::

:::proof "v5:eq:determinant-small-time" (uses := "v5:eq:regularized-heat-functions, v5:ext:collar, v5:prop:all-density-short-simple-intensity, v5:prop:regularized-thick-primitive-count")

Integrate the all-topology short-simple intensity against every Gaussian repetition, summing m^-3. Thick-part packing makes the remaining length contribution exponentially small in 1/t.

:::

:::proposition "v5:eq:determinant-large-time" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_large_time_with_time_integrability, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_large_time, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_sub_one_mean, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_sub_one_bound, WP.V5.Stage1.RegularizedHeat.actual_wp_positive_low_heat_bound, WP.V5.Stage1.RegularizedHeat.actual_wp_uniform_expected_high_energy_exponential, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_orbital_heat_large_time_with_time_integrability, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_orbital_heat_large_time, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_orbital_heat_sub_one_mean, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_orbital_heat_sub_one_bound, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_positive_low_heat_bound, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_uniform_expected_high_energy_exponential")
%%%
source := { document := "paper-v5", spans := #[{ page := "243", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:determinant-large-time", citation := "V.15 — The averaged zero-subtracted orbital heat bound at large times", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 643, endLine := 648 } }] }
%%%

*V.15 — The averaged zero-subtracted orbital heat bound at large times.*

For $`t\ge2`, $`n^{-1}\mathbb E|\mathcal B_X(t)-1|\le C_{\alpha_0}t^{-1/2}` and $`\mathbb E\int_T^\infty|\mathcal B_X(t)-1|\,dt/(nt)\le C_{\alpha_0}T^{-1/2}`. No uniform spectral gap is assumed.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* For every positive density bound the centered WP orbital heat has a uniform mean bound of order t^(-1/2) for t at least two. The same estimate gives time integrability with the logarithmic weight.
:::

:::proof "v5:eq:determinant-large-time" (uses := "v5:eq:determinant-small-time, v5:eq:low-energy-tail, v5:eq:regularized-exact-heat, v5:eq:regularized-variation")

Integrate the square-root finite-surface low-energy count by parts, control the complementary signed energy range by heat-weighted variation, and subtract the unique zero mode.

:::

:::definition "v5:def:zero-subtracted-orbital-heat-integral" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actualWpOrbitalHeatIntegral, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_integral_measurable, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_fixed_small_integrable, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_fixed_large_integrable, WP.V5.Stage1.RegularizedHeat.canonical_wp_geometric_mellin_continuation") (uses := "v5:eq:determinant-orbital-limit")
%%%
source := { document := "paper-v5", spans := #[{ page := "243", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The zero-subtracted single-surface orbital heat integral", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 651, endLine := 665 } }] }
%%%

*The zero-subtracted single-surface orbital heat integral.*

$`J_X=\int_0^1\mathcal B_X(t)\,dt/t+\int_1^\infty(\mathcal B_X(t)-1)\,dt/t`; the constant zero mode is subtracted before integration to infinity.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The actual single-surface orbital heat integrates on (0,1), and its original constant eigenmode is subtracted inside the integral on (1,∞). The literal same-surface J\_X is measurable, both integrals have actual endpoint integrability, and the source geometric Mellin continuation uses that zero-subtracted orbital term. The lower endpoint and measurable definition are standard-only. The large-time and continuation checks retain the exact ten registered ordinary spectral leaves.
:::

:::proof "v5:def:zero-subtracted-orbital-heat-integral"

Definition and convergence from the two endpoint estimates.

:::

:::proposition "v5:prop:determinant-integral-limit" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_whole_orbital_integral_L1, WP.V5.Stage1.RegularizedHeat.wp_orbital_heat_limit_integral_properties, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_compact_integral_L1, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_whole_orbital_integral_L1, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_orbital_heat_compact_integral_L1")
%%%
source := { document := "paper-v5", spans := #[{ page := "243", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Convergence and continuity of the orbital heat integral", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 651, endLine := 667 } }] }
%%%

*Convergence and continuity of the orbital heat integral.*

$`0\le\mathcal B_\theta(t)\le C_{\alpha_0}\min(\sqrt t,t^{-1/2})`, so $`I_\theta=\int_0^\infty\mathcal B_\theta(t)dt/t` is finite. Moreover $`\mathbb E|J_X/n-I_\theta|\to0`, and I\_theta is continuous on compact theta intervals.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Convergence in mean holds first on compact time intervals and then for the entire normalized orbital integral, including density zero. The positive limit is the integral previously identified on the same family.
:::

:::proof "v5:prop:determinant-integral-limit" (uses := "v5:def:zero-subtracted-orbital-heat-integral, v5:eq:determinant-large-time, v5:eq:determinant-small-time, v5:eq:regularized-analytic-L1")

First restrict time to \[epsilon,T\], use the local uniform heat limit, and then remove both ends using the averaged estimates; the subtracted constant costs log(T)/n.

:::

:::proposition "v5:prop:selberg-gaussian-mellin" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_full_orbital_heat_mellin_euler, WP.V5.Stage1.RegularizedHeat.actual_full_orbital_heat_mellin")
%%%
source := { document := "paper-v5", spans := #[{ page := "244", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The oriented Selberg product as a Gaussian heat integral", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 669, endLine := 677 } }] }
%%%

*The oriented Selberg product as a Gaussian heat integral.*

For real $`s>1` and $`q=s(s-1)`, $`\int_0^\infty e^{-qt}\mathcal B_X(t)dt/t=\sum_\gamma\sum_{m\ge1}e^{-sm\ell_\gamma}/(m(1-e^{-m\ell_\gamma}))=-\log Z_X(s)`. Gamma runs over oriented primitives, so no additional factor appears.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The actual complete finite-area oriented Gaussian heat Mellin transform is integrable for real s>1 and equals both the literal repetition sum and negative log of the same Selberg product, using standard axioms.
:::

:::proof "v5:prop:selberg-gaussian-mellin" (uses := "v5:def:oriented-selberg-product, v5:eq:regularized-heat-functions")

Use nonnegative Tonelli exchange and the elementary Gaussian integral term by term; expand the logarithm of the Selberg product.

:::

:::proposition "v5:eq:selberg-derivative-heat" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.actual_wp_selberg_complex_continuation, WP.V5.Stage1.RegularizedHeat.actual_wp_selberg_derivative_log, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_selberg_complex_continuation, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_selberg_derivative_log")
%%%
source := { document := "paper-v5", spans := #[{ page := "244", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:selberg-derivative-heat", citation := "V.16 — The exact zero-subtracted heat identity for Selberg derivative", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 687, endLine := 690 } }] }
%%%

*V.16 — The exact zero-subtracted heat identity for Selberg derivative.*

For each individual surface, $`\log Z_X'(1)=\gamma_{\rm E}-J_X` and $`Z_X'(1)>0`, where $`J_X=\int_0^1\mathcal B_X(t)dt/t+\int_1^\infty(\mathcal B_X(t)-1)dt/t`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* On every stable surface the local continuation agrees with the Euler product near one from the right. Its derivative at one is positive and the logarithm is Euler’s constant minus the orbital heat integral.
:::

:::proof "v5:eq:selberg-derivative-heat" (uses := "v5:def:zero-subtracted-orbital-heat-integral, v5:eq:regularized-variation, v5:ext:selberg-simple-zero, v5:prop:selberg-gaussian-mellin")

Use Tonelli and the Gaussian Mellin integral for s>1, the simple Selberg zero at one, and the exponential-integral constant -gamma\_E. This exact identity is derived here for the paper convention.

:::

:::proposition "v5:prop:geometric-selberg-determinant-identity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.canonical_wp_geometric_mellin_continuation, WP.V5.Stage1.RegularizedHeat.actual_wp_geometric_log_determinant_eq, WP.V5.Stage1.RegularizedHeat.actual_wp_orbital_heat_mellin_entire, WP.V5.Stage1.RegularizedHeat.geometric_mellin_derivative_normalization, WP.V5.Stage1.RegularizedHeat.joint_canonical_wp_geometric_mellin_continuation, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_geometric_log_determinant_eq, WP.V5.Stage1.RegularizedHeat.joint_actual_wp_orbital_heat_mellin_entire, WP.V5.Stage1.RegularizedHeat.joint_geometric_mellin_derivative_normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "244", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The exact geometric/Selberg determinant normalization", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 691, endLine := 705 } }] }
%%%

*The exact geometric/Selberg determinant normalization.*

The Mellin continuation is $`\zeta_X^{\rm geom}(w)=A_X\zeta_{\mathbb H}(w)+(J_X(w)-1/w)/\Gamma(w)`, with J\_X(w) entire. Therefore $`\log\det{}_{\rm geom}'\Delta_X=A_XE_{\mathbb H}+\log Z_X'(1)`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The entire orbital Mellin transform and the plane contribution give the geometric continuation and its derivative at zero. The single-surface logarithm is area times the plane density plus the logarithm of the Selberg derivative.
:::

:::proof "v5:prop:geometric-selberg-determinant-identity" (uses := "v5:eq:geometric-determinant-definition, v5:eq:selberg-derivative-heat, v5:ext:hyperbolic-plane-mellin")

Use single-surface endpoint decay, the hyperbolic-plane Mellin constant, and $`1/\Gamma(w)=w+\gamma_Ew^2+O(w^3)`; retain the exact zero subtraction and regularization.

:::

:::proposition "v5:prop:determinant-orbital-strict-positivity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.RegularizedHeat.wp_orbital_heat_limit_integral_properties, WP.V5.Stage1.RegularizedHeat.wp_orbital_heat_limit_strictly_positive, WP.V5.Stage1.RegularizedHeat.wp_orbital_heat_limit_integral_strictly_positive, WP.V5.Stage1.RegularizedHeat.determinant_pants_window_positive_mean, WP.V5.Stage1.RegularizedHeat.joint_wp_orbital_heat_limit_integral_properties, WP.V5.Stage1.RegularizedHeat.joint_wp_orbital_heat_limit_strictly_positive, WP.V5.Stage1.RegularizedHeat.joint_wp_orbital_heat_limit_integral_strictly_positive, WP.V5.Stage1.RegularizedHeat.joint_determinant_pants_window_positive_mean")
%%%
source := { document := "paper-v5", spans := #[{ page := "244", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Short two-cusp pants make the limiting integral positive", text := some { path := "source/arxiv-v5/appO1-fixed-window-proofs.tex", startLine := 707, endLine := 720 } }] }
%%%

*Short two-cusp pants make the limiting integral positive.*

For any fixed short interval $`[\ell_0,\ell_1]\subset(0,d)`, $`\mathbb E C_2/n\ge(n-1)V_{g,n-1}\int_{\ell_0}^{\ell_1}L\,dL/(2V_{g,n})`; its right side has a positive limit. Thus $`\mathcal B_\theta(t)>0` for every fixed t>0 and $`I_\theta>0`.

*Parameters and scope.* Use the exact regime of the component: sublinear sqrt(g)<<n<<g; positive n/g->lambda; or n->infinity,g/n->theta All spectral counts exclude the constant unless explicitly included by the regularized measure Polynomial degree Q is taken at its stated logarithmic/power/fixed order; repetition cutoffs and supports precede the surface limit

*Formalization boundary.* The pants-window mean uses the actual WP integration formula. The limiting orbital heat is positive at all positive times and nonnegative densities. Its logarithmic integral is finite, strictly positive and continuous through density zero.
:::

:::proof "v5:prop:determinant-orbital-strict-positivity" (uses := "v5:claim:volume-ratio-limits, v5:eq:regularized-analytic-L1, v5:ext:boundary-volume-majorant, v5:ext:fixed-genus, v5:ext:mir-integration")

Use Mirzakhani integration, nonnegative boundary coefficients, the uniform cusp ratio (fixed-genus Manin–Zograf at bounded genus), and the positive minimum first-repetition heat weight.

:::
