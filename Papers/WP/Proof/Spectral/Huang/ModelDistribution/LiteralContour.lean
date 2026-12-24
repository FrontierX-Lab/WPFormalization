import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.LiteralCoreClassics
import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Literal
import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Continuation
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualWeighted.Complete
import Papers.WP.Proof.Topology.PlanarJordan
import Papers.WP.Proof.Topology.PlanarRegions

/-! The original Cauchy contour and the jump of its finite-remainder
continuation for the same actual zeta and weighted WP distribution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Spectral.ModelDistribution
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanSource CriticalCountProof ShiftedFourier
open ModelZeta ZetaSplit IntegratedAnalytic ActualResolvent FiniteCauchy ModelCauchy
open NativeFullAssembly FunnelEnergyProof FunnelPingPongProof HeckePoincareProof
open MeasureTheory Set
open scoped Distributions

section Weighted
variable (hSchulze : SchulzeExact.JointNormalizedContinuityTarget)
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)

/-- Chosen extension of the ordinary fixed-n WP coefficient functional,
with the required polynomial and jet properties proved by the source. -/
def literalWeightedExtension : ActualWeightedExtension G H A b :=
  (ActualSourceWeighted.actual_source_weighted_extension_with_functional G H A B W D b).choose

theorem literal_weighted_extension_functional :
    (literalWeightedExtension G H A B W D b).functional =
      ActualSourceWeighted.actualWeightedFunctional G H A b :=
  (ActualSourceWeighted.actual_source_weighted_extension_with_functional G H A B W D b).choose_spec

/-- The weighted second difference of the three ordinary fixed-n
coefficient extensions, as in the Cauchy transform of the paper. -/
def literalWeightedSecond (phi : RealTest) : ℂ :=
  let F := ActualSourceWeighted.actualWeightedFunctional G H A b
  ((F 3 phi - 2 * F 2 phi + F 1 phi : ℝ) : ℂ)

include B W D in
/-- Equation (15.16) for the actual weighted WP distribution and the
literal source zeta family, on every original real `v > F(sigma)`. -/
theorem literal_closed_funnel_cauchy_contour :
    ∃ (T : ComplexDistribution) (C : ℂ → ℂ),
      (∀ phi : RealTest, T phi = literalWeightedSecond G H A b phi) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      CauchyRepresentation T C ∧
      DifferentiableOn ℂ C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T phi))ᶜ ∧
      ∀ (sigma v : ℝ), 1 < sigma → (sourceMultiplierF b (sigma : ℂ)).re < v →
        Integrable (fun r : ℝ => sourceMultiplierF b (verticalCurve sigma r) /
          ((v : ℂ) - sourceMultiplierF b (verticalCurve sigma r)) *
            actualA (literalSchulzeZeta hSchulze) (verticalCurve sigma r)) ∧
        C (v : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ r : ℝ, sourceMultiplierF b (verticalCurve sigma r) /
            ((v : ℂ) - sourceMultiplierF b (verticalCurve sigma r)) *
              actualA (literalSchulzeZeta hSchulze) (verticalCurve sigma r) := by
  obtain ⟨T, C, hT, hs, hC, hdiff, hcontour⟩ := source_actual_cauchy_contour G H A B W D
    literal_core_geodesic_background WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
    b (literalWeightedExtension G H A B W D b)
  have hTest : ∀ phi : RealTest, T phi = literalWeightedSecond G H A b phi := by
    simpa only [literal_weighted_extension_functional, literalWeightedSecond] using hT
  exact ⟨T, C, hTest, hs, hC, hdiff,
    hcontour (literalSchulzeZeta hSchulze) (literal_schulze_zeta_continuation hSchulze)⟩

include B W D in
/-- The central contour is deformed, and both original line tails are
retained. The Cauchy difference uses the actual Poincaré-exponent residue.
Its remainder is holomorphic on the full exterior disk `q < ‖v‖`. -/
theorem literal_closed_funnel_cauchy_remainder (q Smin : ℝ) (hq : 1 < q) :
    ∃ (T : ComplexDistribution) (C : ℂ → ℂ) (a sigma0 S R : ℝ),
      (∀ phi : RealTest, T phi = literalWeightedSecond G H A b phi) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      CauchyRepresentation T C ∧
      DifferentiableOn ℂ C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T phi))ᶜ ∧
      1 / 2 < a ∧ a < sigma0 ∧ sigma0 < 1 ∧ Smin ≤ S ∧ 0 < S ∧ 0 < R ∧
      AnalyticOnNhd ℂ (contourRemainder b (literalSchulzeZeta hSchulze) S a sigma0 R) {v : ℂ | q < ‖v‖} ∧
      ∀ v : ℝ, (sourceMultiplierF b (2 : ℂ)).re < v →
        C (v : ℂ) - (∫ s in Ioc 0 S, literalResidue b v s) =
          contourRemainder b (literalSchulzeZeta hSchulze) S a sigma0 R (v : ℂ) := by
  obtain ⟨T, C, a, sigma0, S, R, hT, hs, hC, hdiff, ha, hasigma, hsig, hSmin, hS, hR, hhol, heq⟩ :=
    exists_actual_cauchy_model_difference_beyond G H A B W D SchulzeExact.literalNormalSourceFamily
      literal_core_geodesic_background WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
      (literalSchulzeZeta hSchulze) (literal_schulze_zeta_continuation hSchulze)
      b (literalWeightedExtension G H A B W D b)
      q hq Smin
  have hTest : ∀ phi : RealTest, T phi = literalWeightedSecond G H A b phi := by
    simpa only [literal_weighted_extension_functional, literalWeightedSecond] using hT
  refine ⟨T, C, a, sigma0, S, R, hTest, hs, hC, hdiff, ha, hasigma, hsig, hSmin, hS, hR, hhol, ?_⟩
  intro v hv
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => literal_residue_eq b v s hs.1)]
  exact heq v hv
end Weighted

/-- The multiplier coordinate of the actual Poincaré exponent at physical
positive waist. The extension by zero is only for integration notation. -/
def literalModelCoordinate (b : HuangBump) (s : ℝ) : ℝ :=
  if hs : 0 < s then (literalModelPoint b ⟨s, hs⟩).re else 0

theorem literal_model_coordinate_eq (b : HuangBump) (s : ℝ) (hs : 0 < s) :
    literalModelCoordinate b s = modelPoint b s := by
  rw [literalModelCoordinate, dite_eq_left hs, literalModelPoint, actual_waist_surface_exponent]
  rfl

/-- The paper-specific use of the classical Cauchy jump. The finite
model measure has the genuine multiplier coordinate. Both real-line
boundaries are used on all tests above `q`, including the upper endpoint. -/
theorem literal_closed_funnel_cauchy_jump
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (q : ℝ) (hq : 1 < q) :
    ∃ (T : ComplexDistribution) (S : ℝ),
      (∀ phi : RealTest, T phi = literalWeightedSecond G H A b phi) ∧
      0 < S ∧ (∀ s : ℝ, S ≤ s → literalModelCoordinate b s < q) ∧
      ∀ phi : RealTest, tsupport phi ⊆ Ioi q →
        T phi = ∫ s in Ioc 0 S, ((FunnelLaplace.waistWeight s * literalModelCoordinate b s : ℝ) : ℂ) *
          (phi (literalModelCoordinate b s) : ℂ) := by
  obtain ⟨T, S, hT, hS, htail, heq⟩ := source_actual_weighted_distribution_above_one
    G H A B W D SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
    (literalSchulzeZeta SchulzePrior.joint_normalized_continuity)
    (literal_schulze_zeta_continuation SchulzePrior.joint_normalized_continuity)
    b (literalWeightedExtension G H A B W D b) q hq
  have hTest : ∀ phi : RealTest, T phi = literalWeightedSecond G H A b phi := by
    simpa only [literal_weighted_extension_functional, literalWeightedSecond] using hT
  refine ⟨T, S, hTest, hS, ?_, ?_⟩
  · intro s hs
    rw [literal_model_coordinate_eq b s (hS.trans_le hs)]
    exact htail s hs
  · intro phi hphi
    rw [heq phi hphi, finite_model_distribution_physical]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [literal_model_coordinate_eq b s hs.1]

end WP.V5.Spectral.ModelDistribution
