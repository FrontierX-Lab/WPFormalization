import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualFullCollarEnergy

/-! The original simple loop supplies both true periodicity and geometric
injectivity. The physical radial/angular energy is the SAME quotient energy;
all complex modes and both genuine full-collar endpoint means are retained. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

theorem actual_full_collar_mass_le_endpoint_energy
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (u : ActualPDE.Surface Gamma → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ 1)
    (hperiod : ∀ r : ℝ, complexConjugatedFermiPullback Gamma u A ell (r, 1) =
      complexConjugatedFermiPullback Gamma u A ell (r, 0))
    (hinj : InjOn (OrbitSurface.projection Gamma) (conjugatedFermiPeriodStrip A ell R)) :
    let v := complexConjugatedFermiPullback Gamma u A ell
    (∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
      ‖u z‖ ^ 2 ∂OrbitSurface.area Gamma) ≤
      2 * ell * Real.sinh R *
        (‖actualRadialCoefficient v 0 R‖ ^ 2 + ‖actualRadialCoefficient v 0 (-R)‖ ^ 2) +
        8 * ∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
          complexSurfaceGradientDensity Gamma u hu z ∂OrbitSurface.area Gamma := by
  have hm := actual_full_collar_C1_mass_bound Gamma u hu A ell R hell hR hperiod hinj
  let v := complexConjugatedFermiPullback Gamma u A ell
  have hv := contDiff_complexConjugatedFermiPullback Gamma u hu A ell
  have he := actual_full_collar_physical_energy_eq Gamma u hu A ell R hell hR hinj
  rw [physicalCylinderEnergy_eq_coordinate_sums ell (-R) R hell v hv] at he
  have hangular : 0 ≤ ∫ r in (-R)..R, (ell * Real.cosh r)⁻¹ *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) :=
    intervalIntegral.integral_nonneg (neg_le_self hR) fun r _ =>
      mul_nonneg (inv_nonneg.mpr (mul_pos hell (Real.cosh_pos r)).le)
        (intervalIntegral.integral_nonneg zero_le_one (fun theta _ => sq_nonneg _))
  have hb : 0 ≤ ell * Real.cosh R := (mul_pos hell (Real.cosh_pos R)).le
  have hsq : (ell * Real.cosh R) ^ 2 ≤ 1 := by nlinarith
  have hpi := Real.pi_gt_three
  have hden : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)
  have hC : (ell * Real.cosh R) ^ 2 / (2 * Real.pi) ^ 2 ≤ 8 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hterm := mul_le_mul_of_nonneg_right hC hangular
  dsimp only at hm ⊢
  change _ = _ at he
  linarith

theorem actual_simple_loop_full_collar_mass
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (u : ActualPDE.Surface Gamma → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet)
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (R : ℝ) (hR : 0 < R) (hwidth : R ≤ Real.arsinh
      (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2)))
    (hsmall : translationLength gamma * Real.cosh R ≤ 1) :
    let ell := translationLength (gamma : SL(2, ℝ))
    let A := conjugator gamma hgamma
    let v := complexConjugatedFermiPullback Gamma u A ell
    (∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
      ‖u z‖ ^ 2 ∂OrbitSurface.area Gamma) ≤
      2 * ell * Real.sinh R *
        (‖actualRadialCoefficient v 0 R‖ ^ 2 + ‖actualRadialCoefficient v 0 (-R)‖ ^ 2) +
        8 * ∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
          complexSurfaceGradientDensity Gamma u hu z ∂OrbitSurface.area Gamma := by
  apply actual_full_collar_mass_le_endpoint_energy Gamma u hu _ _ R
    (translationLength_pos gamma hgamma) hR.le hsmall
  · intro r
    simpa using actual_quotient_Fermi_periodic Gamma u gamma hgamma r 0
  · exact actual_simple_collar_period_strip_injective Gamma f hf F hF gamma hend hgamma R hwidth

end WP.V5.Stage1.FermiCollar
