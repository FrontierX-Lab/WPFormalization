import Papers.WP.Proof.Spectral.ActualSimpleHeat.SimpleLimitExponentialDensity
import Papers.WP.Proof.Spectral.ActualSimpleHeat.ActualSimpleHeatCatalogue
import Papers.WP.Proof.Spectral.ActualSimpleHeat.SmoothEvenHeatCutoffs
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.PrimitiveHeatInversePeriod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The literal all-repetition complex simple limiting integral is finite.
The physical length Jacobian cancels the short-period inverse envelope,
while a retained Gaussian controls the entire noncompact length range. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
open scoped BigOperators Topology
namespace WP.V5.Stage1.RegularizedHeat.SimpleHeat
open WP WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.OrbitalGaussian WP.V5.Stage1.RegularizedHeat.HeatExpectation

lemma cutoff_repetition_norm_le_full (ell : ℝ) (chi : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) (z : ℂ) (n : ℕ) :
    ‖cutoffHeatRepetition ell chi z n‖ ≤
      ‖cutoffHeatRepetition ell (fun _ => 0) z n‖ := by
  let u := ((n : ℝ) + 1) * ell
  have he : cutoffHeatRepetition ell chi z n =
      ((1 - chi u : ℝ) : ℂ) * cutoffHeatRepetition ell (fun _ => 0) z n := by
    simp only [cutoffHeatRepetition, sub_zero, mul_one]
    push_cast
    dsimp [u]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hchi u).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hchi u).1])

lemma full_waist_jacobian_gaussian (ell C c : ℝ) (hell : 0 < ell)
    (hC : 0 < C) (hc : 0 < c) (z : ℂ)
    (hkernel : ∀ u : ℝ, ‖geodesicHeatKernel z u‖ ≤ C * Real.exp (-c * u ^ 2)) :
    ell * (∑' n : ℕ, ‖cutoffHeatRepetition ell (fun _ => 0) z n‖) ≤
      (C * Real.sqrt (Real.pi / (c / 2))) * Real.exp (-(c / 2) * ell ^ 2) := by
  have hs := (full_repetition_norm_tsum_inverse_period ell C c hell hC hc z hkernel).1
  have hm := gaussian_period_sampling (c / 2) ell (by positivity) hell
  let D := 2 * C * Real.exp (-(c / 2) * ell ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpoint (n : ℕ) : ell * ‖cutoffHeatRepetition ell (fun _ => 0) z n‖ ≤
      D * (ell * Real.exp (-(c / 2) * (((n : ℝ) + 1) * ell) ^ 2)) := by
    let u := ((n : ℝ) + 1) * ell
    have hu : ell ≤ u := by dsimp [u]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hexp : Real.exp (-c * u ^ 2) ≤
        Real.exp (-(c / 2) * ell ^ 2) * Real.exp (-(c / 2) * u ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh : ell ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hell.le hu 2
      nlinarith
    have hb := mul_le_mul_of_nonneg_left
      (full_repetition_norm_bound ell C c hell hC z hkernel n) hell.le
    calc
      _ ≤ ell * ((2 * C / ell) * (ell * Real.exp (-c * u ^ 2))) := hb
      _ = (2 * C * ell) * Real.exp (-c * u ^ 2) := by field_simp
      _ ≤ (2 * C * ell) *
          (Real.exp (-(c / 2) * ell ^ 2) * Real.exp (-(c / 2) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by dsimp [D, u]; ring
  calc
    _ = ∑' n : ℕ, ell * ‖cutoffHeatRepetition ell (fun _ => 0) z n‖ := tsum_mul_left.symm
    _ ≤ ∑' n : ℕ, D *
        (ell * Real.exp (-(c / 2) * (((n : ℝ) + 1) * ell) ^ 2)) :=
      (hs.mul_left ell).tsum_le_tsum hpoint (hm.1.mul_left D)
    _ = D * (∑' n : ℕ, ell * Real.exp (-(c / 2) * (((n : ℝ) + 1) * ell) ^ 2)) :=
      tsum_mul_left
    _ ≤ D * (Real.sqrt (Real.pi / (c / 2)) / 2) :=
      mul_le_mul_of_nonneg_left hm.2 hD
    _ = _ := by dsimp [D]; ring

lemma complex_waist_norm_le_full (ell : ℝ) (hell : 0 < ell) (chi : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) (z : ℂ) (hz : 0 < z.re) :
    ‖complexWaistWeight chi z ell‖ ≤
      ∑' n : ℕ, ‖cutoffHeatRepetition ell (fun _ => 0) z n‖ := by
  obtain ⟨C, c, hC, hc, hb⟩ := geodesicHeatKernel_uniform_gaussian {z}
    isCompact_singleton (by intro w hw; simpa only [mem_singleton_iff.mp hw] using hz)
  have hs := (full_repetition_norm_tsum_inverse_period ell C c hell hC hc z
    (hb z (mem_singleton z))).1
  exact tsum_of_norm_bounded hs.hasSum (cutoff_repetition_norm_le_full ell chi hchi z)

lemma measurable_complexWaistWeight (chi : ℝ → ℝ) (hchi : Measurable chi) (z : ℂ) :
    Measurable (complexWaistWeight chi z) := by
  unfold complexWaistWeight
  apply Measurable.tsum
  intro n
  unfold cutoffHeatRepetition geodesicHeatKernel
  fun_prop

def simpleHeatLimitIntegrand (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (lam : ℝ) (chi : ℝ → ℝ) (z : ℂ) (ell : ℝ) : ℂ :=
  complexWaistWeight chi z ell * ((ell * positivePlanarDensity P G lam ell : ℝ) : ℂ)

def fullSimpleHeatLimit (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ ell in Ioi (0 : ℝ), simpleHeatLimitIntegrand P G lam (fun _ => 0) z ell

lemma linear_gaussian_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun ell : ℝ => Real.exp (ell - c * ell ^ 2)) := by
  have h := (integrable_cexp_quadratic (b := (c : ℂ))
    (by simpa only [Complex.ofReal_re] using hc) 1 0).re
  convert h using 1
  funext ell
  change Real.exp (ell - c * ell ^ 2) =
    (Complex.exp (-(c : ℂ) * (ell : ℂ) ^ 2 + 1 * (ell : ℂ) + 0)).re
  have he : -(c : ℂ) * (ell : ℂ) ^ 2 + 1 * (ell : ℂ) + 0 =
      ((ell - c * ell ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.exp_ofReal_re]

lemma limiting_jacobian_continuous_positive (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (lam : ℝ) (hlam : 0 < lam) :
    ContinuousOn (fun ell => ell * positivePlanarDensity P G lam ell) (Ioi (0 : ℝ)) := by
  intro ell hell
  have hell' : 0 < ell := hell
  have hlocal := SmallWaist.limiting_jacobian_continuousOn P G lam hlam (ell + 1)
    (by linarith)
  have hx : ell ∈ interior (Icc (0 : ℝ) (ell + 1)) := by
    rw [interior_Icc]
    exact ⟨hell', by linarith⟩
  exact (hlocal.continuousAt (mem_interior_iff_mem_nhds.mp hx)).continuousWithinAt

lemma simple_limit_integrand_aestronglyMeasurable (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (lam : ℝ) (hlam : 0 < lam)
    (chi : ℝ → ℝ) (hmchi : Measurable chi) (z : ℂ) :
    AEStronglyMeasurable (simpleHeatLimitIntegrand P G lam chi z)
      (volume.restrict (Ioi (0 : ℝ))) :=
  (measurable_complexWaistWeight chi hmchi z).aestronglyMeasurable.mul
    ((Complex.continuous_ofReal.comp_continuousOn
      (limiting_jacobian_continuous_positive P G lam hlam)).aestronglyMeasurable
        measurableSet_Ioi)

lemma literal_complex_simple_limit_common_majorant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (lam : ℝ) (hlam : 0 < lam)
    (z : ℂ) (hz : 0 < z.re) :
    ∃ E c : ℝ, 0 ≤ E ∧ 0 < c ∧ ∀ chi : ℝ → ℝ,
      (∀ u, 0 ≤ chi u ∧ chi u ≤ 1) → ∀ ell : ℝ, 0 < ell →
        ‖simpleHeatLimitIntegrand P G lam chi z ell‖ ≤
          E * Real.exp (ell - c * ell ^ 2) := by
  obtain ⟨C, c, hC, hc, hb⟩ := geodesicHeatKernel_uniform_gaussian {z}
    isCompact_singleton (by intro w hw; simpa only [mem_singleton_iff.mp hw] using hz)
  obtain ⟨D, hD, hden⟩ := literal_positive_planar_density_exponential_bound P G lam hlam
  let E := C * Real.sqrt (Real.pi / (c / 2)) * D
  refine ⟨E, c / 2, by dsimp [E]; positivity, by positivity, ?_⟩
  intro chi hchi ell hell
  have hd := hden ell hell.le
  have hw := full_waist_jacobian_gaussian ell C c hell hC hc z (hb z (mem_singleton z))
  have hn := mul_le_mul_of_nonneg_left (complex_waist_norm_le_full ell hell chi hchi z hz)
    hell.le
  unfold simpleHeatLimitIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hell.le hd.1)]
  calc
    _ = (ell * ‖complexWaistWeight chi z ell‖) * positivePlanarDensity P G lam ell := by ring
    _ ≤ ((C * Real.sqrt (Real.pi / (c / 2))) * Real.exp (-(c / 2) * ell ^ 2)) *
        (D * Real.exp ell) := mul_le_mul (hn.trans hw) hd.2 hd.1 (by positivity)
    _ = E * Real.exp (ell - (c / 2) * ell ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add]
      dsimp [E]
      ring

lemma literal_complex_simple_limit_integrable (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (lam : ℝ) (hlam : 0 < lam)
    (chi : ℝ → ℝ) (hmchi : Measurable chi)
    (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (simpleHeatLimitIntegrand P G lam chi z) (Ioi (0 : ℝ)) := by
  obtain ⟨E, c, _hE, hc, hb⟩ :=
    literal_complex_simple_limit_common_majorant P G lam hlam z hz
  apply (((linear_gaussian_integrable c hc).const_mul E).integrableOn).mono'
    (simple_limit_integrand_aestronglyMeasurable P G lam hlam chi hmchi z)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ell hell
  exact hb chi hchi ell hell

end WP.V5.Stage1.RegularizedHeat.SimpleHeat
