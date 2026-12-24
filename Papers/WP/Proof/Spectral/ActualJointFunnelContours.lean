import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour
import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.LiteralClosedSplit
import Papers.WP.Proof.Spectral.Huang.ActualEta.LiteralIdentification
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSchulzeVerifiedTargets
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! A common actual marked family for the literal funnel zeta and Cauchy formulas. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open WP.V5.Spectral
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "S₀" =>
  (SchulzeExact.schulze_actual_targets SchulzeExact.literalNormalSourceFamily).1

namespace WP.V5.Spectral.ModelDistribution

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanSource CriticalCountProof ShiftedFourier
open ModelZeta ZetaSplit IntegratedAnalytic ActualResolvent FiniteCauchy ModelCauchy
open NativeFullAssembly FunnelEnergyProof FunnelPingPongProof HeckePoincareProof
open MeasureTheory Set
open scoped Distributions

theorem joint_literal_closed_funnel_cauchy_remainder :
    ∀ (b : HuangBump) (q Smin : ℝ) (_hq : 1 < q),
    ∃ (T : ComplexDistribution) (C : ℂ → ℂ) (a sigma0 S R : ℝ),
      (∀ phi : RealTest, T phi = literalWeightedSecond (G₀) (H₀) (U₀) b phi) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      CauchyRepresentation T C ∧
      DifferentiableOn ℂ C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T
        phi))ᶜ ∧
      1 / 2 < a ∧ a < sigma0 ∧ sigma0 < 1 ∧ Smin ≤ S ∧ 0 < S ∧ 0 < R ∧
      AnalyticOnNhd ℂ (contourRemainder b (literalSchulzeZeta S₀) S a sigma0 R) {v : ℂ | q <
        ‖v‖} ∧
      ∀ v : ℝ, (sourceMultiplierF b (2 : ℂ)).re < v →
        C (v : ℂ) - (∫ s in Ioc 0 S, literalResidue b v s) =
          contourRemainder b (literalSchulzeZeta S₀) S a sigma0 R (v : ℂ) :=
  literal_closed_funnel_cauchy_remainder S₀ G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)

end WP.V5.Spectral.ModelDistribution

namespace WP.V5.Spectral.ModelDistribution

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanSource CriticalCountProof ShiftedFourier
open ModelZeta ZetaSplit IntegratedAnalytic ActualResolvent FiniteCauchy ModelCauchy
open NativeFullAssembly FunnelEnergyProof FunnelPingPongProof HeckePoincareProof
open MeasureTheory Set
open scoped Distributions

theorem joint_literal_closed_funnel_cauchy_jump :
    ∀ (b : HuangBump)
    (q : ℝ) (_hq : 1 < q),
    ∃ (T : ComplexDistribution) (S : ℝ),
      (∀ phi : RealTest, T phi = literalWeightedSecond (G₀) (H₀) (U₀) b phi) ∧
      0 < S ∧ (∀ s : ℝ, S ≤ s → literalModelCoordinate b s < q) ∧
      ∀ phi : RealTest, tsupport phi ⊆ Ioi q →
        T phi = ∫ s in Ioc 0 S, ((FunnelLaplace.waistWeight s * literalModelCoordinate b s : ℝ)
          : ℂ) *
          (phi (literalModelCoordinate b s) : ℂ) :=
  literal_closed_funnel_cauchy_jump G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)

end WP.V5.Spectral.ModelDistribution

namespace WP.V5.Spectral.ModelDistribution

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanSource CriticalCountProof ShiftedFourier
open ModelZeta ZetaSplit IntegratedAnalytic ActualResolvent FiniteCauchy ModelCauchy
open NativeFullAssembly FunnelEnergyProof FunnelPingPongProof HeckePoincareProof
open MeasureTheory Set
open scoped Distributions

theorem joint_literal_closed_funnel_cauchy_contour :
    ∀ (b : HuangBump),
    ∃ (T : ComplexDistribution) (C : ℂ → ℂ),
      (∀ phi : RealTest, T phi = literalWeightedSecond (G₀) (H₀) (U₀) b phi) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      CauchyRepresentation T C ∧
      DifferentiableOn ℂ C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T
        phi))ᶜ ∧
      ∀ (sigma v : ℝ), 1 < sigma → (sourceMultiplierF b (sigma : ℂ)).re < v →
        Integrable (fun r : ℝ => sourceMultiplierF b (verticalCurve sigma r) /
          ((v : ℂ) - sourceMultiplierF b (verticalCurve sigma r)) *
            actualA (literalSchulzeZeta S₀) (verticalCurve sigma r)) ∧
        C (v : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ r : ℝ, sourceMultiplierF b (verticalCurve sigma r) /
            ((v : ℂ) - sourceMultiplierF b (verticalCurve sigma r)) *
              actualA (literalSchulzeZeta S₀) (verticalCurve sigma r) :=
  literal_closed_funnel_cauchy_contour S₀ G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)

end WP.V5.Spectral.ModelDistribution

namespace WP.V5.Spectral.ZetaSplit

open MeasureTheory Set
open WP WP.External WP.V5.Spectral ModelZeta IntegratedAnalytic
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelEnergyProof

theorem joint_literal_closed_funnel_logDerivative :
    (∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedError (literalSchulzeZeta S₀ s) s.val) (rightHalfPlane (1 /
        2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) →
        logDeriv (literalSchulzeZeta S₀ s) z =
          (2 * z - 1) / ((actualFunnelEnergy literalFunnelFamily s : ℂ) - z * (1 - z)) +
            logDeriv (waistFactor s.val) z + regularizedError (literalSchulzeZeta S₀ s) s.val z) ∧
    (∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (literalSchulzeZeta S₀ s) s.val z‖ ≤ M) ∧
    (∀ s : Waist, ∀ z ∈ rightHalfPlane (1 / 2),
      logDeriv (waistFactor s.val) z = waistLogSeries s.val z) ∧
    (∀ S : ℝ, 0 < S → ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      ∀ z : ℂ, 1 / 2 ≤ z.re → ‖logDeriv (waistFactor s) z‖ ≤ C * (1 + |Real.log s|)) ∧
    (∀ S : ℝ, 0 < S → ∀ z ∈ rightHalfPlane (1 / 2),
      IntegrableOn (fun s : ℝ => (FunnelLaplace.waistWeight s : ℂ) * logDeriv (waistFactor s) z)
        (Ioc 0 S)) :=
  literal_closed_funnel_logDerivative S₀ J₀

end WP.V5.Spectral.ZetaSplit

namespace WP.V5.Spectral.ZetaSplit

open MeasureTheory Set
open WP WP.External WP.V5.Spectral ModelZeta IntegratedAnalytic
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelEnergyProof

theorem joint_literal_closed_funnel_zeta_integral_split :
    ∀ (sigma0 : ℝ) (_hsigma : 1 / 2 < sigma0),
    ∃ a S : ℝ, 1 / 2 < a ∧ a < sigma0 ∧ a < 1 ∧ 0 < S ∧
      AnalyticOnNhd ℂ (splitRemainder (literalSchulzeZeta S₀) S) (rightHalfPlane a) ∧
      ∀ z : ℂ, 1 < z.re →
        IntegrableOn (zetaIntegrand (literalSchulzeZeta S₀) z) (Ioi 0) ∧
        IntegrableOn (literalModelIntegrand z) (Ioc 0 S) ∧
        actualA (literalSchulzeZeta S₀) z =
          (∫ s in Ioc 0 S, literalModelIntegrand z s) + splitRemainder (literalSchulzeZeta S₀) S
            z :=
  literal_closed_funnel_zeta_integral_split S₀ J₀

end WP.V5.Spectral.ZetaSplit

namespace WP.V5.Spectral.ActualEta

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanSource NormalQuadraticWaist NativeFullAssembly
open ModelDistribution ZetaSplit MeasureTheory Set

theorem joint_literal_closed_funnel_exceptional_measure :
    ∀ (b : HuangBump),
    ∃ V : ActualExceptionalRealization (G₀) (H₀) (U₀) b,
      V.measureOnReal = physicalWaistWeightMeasure.map (literalModelCoordinate b) ∧
      V.measureOnReal {huangMultiplierA b} = 0 :=
  literal_closed_funnel_exceptional_measure G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)

end WP.V5.Spectral.ActualEta

namespace WP.V5.Spectral.ZetaSplit

open MeasureTheory Set
open WP WP.External WP.V5.Spectral ModelZeta IntegratedAnalytic
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelEnergyProof

theorem joint_literal_closed_funnel_regularized_zeta :
    (∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedZeta (literalSchulzeZeta S₀ s) s.val) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2),
        regularizedZeta (literalSchulzeZeta S₀ s) s.val z ≠ 0 ∧
        (z ≠ (modelExponent s.val : ℂ) →
          regularizedZeta (literalSchulzeZeta S₀ s) s.val z =
            literalSchulzeZeta S₀ s z / (waistFactor s.val z *
              ((actualFunnelEnergy literalFunnelFamily s : ℂ) - z * (1 - z))))) ∧
    ActualPinchingRegularizationTarget (literalSchulzeZeta S₀) :=
  literal_closed_funnel_regularized_zeta S₀ J₀

end WP.V5.Spectral.ZetaSplit
