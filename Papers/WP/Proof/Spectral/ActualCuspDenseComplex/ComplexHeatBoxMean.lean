import Papers.WP.Proof.Spectral.ActualCuspDenseComplex.ComplexJacobianSimpleMean
import Papers.WP.Proof.Spectral.ActualSimpleHeat.SimpleLimitHeatIntegrability

/-! The complex heat consumer retains the genuine geodesic heat kernel,
ALL n+1 positive repetitions and the complete actual simple catalog in
each fixed physical primitive-length box. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.RegularizedHeat.SimpleHeat
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

lemma cutoff_complex_heat_waist_jacobian_integrable (R : ℝ)
    (chi : ℝ → ℝ) (hmchi : Measurable chi) (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1)
    (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun L => complexWaistWeight chi z L * (L : ℂ))
      (Icc (0 : ℝ) R) := by
  have hm : Measurable (fun L => complexWaistWeight chi z L * (L : ℂ)) :=
    (measurable_complexWaistWeight chi hmchi z).mul Complex.measurable_ofReal
  apply Integrable.mono' (absolute_full_heat_waist_jacobian_integrable z hz R)
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  change ‖complexWaistWeight chi z L * (L : ℂ)‖ ≤ absoluteFullHeatWaist z L * L
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL.1]
  by_cases hzero : L = 0
  · simp only [hzero, mul_zero, le_refl]
  · have hp : 0 < L := lt_of_le_of_ne hL.1 (Ne.symm hzero)
    exact mul_le_mul_of_nonneg_right
      (complex_waist_norm_le_full L hp chi hchi z hz) hL.1

lemma full_complex_heat_waist_jacobian_integrable (R : ℝ) (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun L => complexWaistWeight (fun _ => 0) z L * (L : ℂ))
      (Icc (0 : ℝ) R) :=
  cutoff_complex_heat_waist_jacobian_integrable R (fun _ => 0) measurable_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) z hz

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem theta_zero_full_complex_simple_heat_box_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hzratio : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R (complexWaistWeight (fun _ => 0) z)) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      simpleSum H X R (complexWaistWeight (fun _ => 0) z) ∂wpProbability G (gs j) (ns j)) /
        (ns j : ℂ)) atTop (𝓝 (∫ L in Icc (0 : ℝ) R,
          complexWaistWeight (fun _ => 0) z L * (L : ℂ) * (criticalPlanarDensity P G L : ℂ))) :=
  theta_zero_complex_simple_mean H T MI gs ns hgp hn hzratio R hR
    (complexWaistWeight (fun _ => 0) z)
    (measurable_complexWaistWeight (fun _ => 0) measurable_const z)
    (full_complex_heat_waist_jacobian_integrable R z hz)

end WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
