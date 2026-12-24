import Papers.WP.Proof.Spectral.Huang.ActualResolvent.CauchySeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute geometric-series integration on the original vertical line.
The actual source inputs are instantiated in Complete, rather than supplied
as a desired contour or second-moment identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualResolvent
open MeasureTheory Set Filter Complex
open scoped _root_.Topology

lemma geometric_complex_hasSum (f a : ℂ) (v : ℝ) (hv : 0 < v) (hf : ‖f‖ < v) :
    HasSum (fun n : ℕ => f^(n+1)*a/(v : ℂ)^(n+1)) (f/((v : ℂ)-f)*a) := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hfC : (v : ℂ)-f ≠ 0 := by
    intro he
    have he' : f=(v : ℂ) := (sub_eq_zero.mp he).symm
    have hbad : v < v := by simpa only [he', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] using hf
    exact (lt_irrefl v) hbad
  have hnorm : ‖f/(v : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    exact (div_lt_one hv).mpr hf
  have hh := ((hasSum_geometric_of_norm_lt_one hnorm).mul_left (f/(v : ℂ))).mul_right a
  convert hh using 1
  · funext n
    rw [div_pow, pow_succ]
    ring
  · field_simp

/-- A TRUE absolute bound for every positive-power summand. -/
lemma geometric_integrand_bound (f a : ℂ) (M K v : ℝ) (hM : 0 ≤ M) (_hK : 0 ≤ K)
    (hv : 0 < v) (hf : ‖f‖ ≤ M) (ha : ‖a‖ ≤ K) (n : ℕ) :
    ‖f^(n+1)*a/(v : ℂ)^(n+1)‖ ≤ (M/v)^n*(K/v*‖f‖) := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hv, pow_succ, pow_succ]
  have hp : ‖f‖^n ≤ M^n := pow_le_pow_left₀ (norm_nonneg _) hf n
  calc
    _ ≤ (M^n*‖f‖)*K/(v^n*v) := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) ha (norm_nonneg _)
        (mul_nonneg (pow_nonneg hM _) (norm_nonneg _))) (by positivity)
    _ = _ := by rw [div_pow]; ring

/-- The entire positive-power series may be integrated absolutely. This is
ordinary dominated convergence proved from explicit geometric bounds. -/
theorem geometric_integral_hasSum (F A : ℝ → ℂ) (M K v : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hv : M < v)
    (hF : Integrable F) (hA : AEStronglyMeasurable A)
    (hFb : ∀ r, ‖F r‖ ≤ M) (hAb : ∀ r, ‖A r‖ ≤ K) :
    Integrable (fun r => F r/((v : ℂ)-F r)*A r) ∧
    HasSum (fun n : ℕ => ∫ r, F r^(n+1)*A r/(v : ℂ)^(n+1))
      (∫ r, F r/((v : ℂ)-F r)*A r) := by
  have hv0 : 0 < v := lt_of_le_of_lt hM hv
  have hq0 : 0 ≤ M/v := div_nonneg hM hv0.le
  have hq1 : ‖M/v‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact (div_lt_one hv0).mpr hv
  have hgeo := (hasSum_geometric_of_norm_lt_one hq1)
  have hboundInt : Integrable (fun r => ∑' n : ℕ, (M/v)^n*(K/v*‖F r‖)) := by
    simp_rw [tsum_mul_right]
    exact (hF.norm.const_mul (K/v)).const_mul ((1-M/v)⁻¹) |>.congr (by
      filter_upwards [] with r
      rw [hgeo.tsum_eq])
  have hmain := hasSum_integral_of_dominated_convergence
    (fun n r => (M/v)^n*(K/v*‖F r‖))
    (fun n => ((hF.aestronglyMeasurable.pow (n+1)).mul hA).mul_const (((v : ℂ)^(n+1))⁻¹))
    (fun n => ae_of_all _ (fun r => geometric_integrand_bound (F r) (A r) M K v
      hM hK hv0 (hFb r) (hAb r) n))
    (ae_of_all _ (fun r => hgeo.summable.mul_right (K/v*‖F r‖))) hboundInt
    (ae_of_all _ (fun r => geometric_complex_hasSum (F r) (A r) v hv0 ((hFb r).trans_lt hv)))
  refine ⟨?_, hmain⟩
  have hden (r : ℝ) : v-M ≤ ‖(v : ℂ)-F r‖ := by
    have hh := norm_sub_norm_le (v : ℂ) (F r)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0] at hh
    linarith [hFb r]
  have hden0 (r : ℝ) : 0 < ‖(v : ℂ)-F r‖ := lt_of_lt_of_le (sub_pos.mpr hv) (hden r)
  have hm : AEStronglyMeasurable (fun r => F r/((v : ℂ)-F r)*A r) :=
    (hF.aestronglyMeasurable.mul ((aestronglyMeasurable_const.sub hF.aestronglyMeasurable).inv₀)).mul hA
  apply ((hF.norm.div_const (v-M)).mul_const K).mono' hm
  filter_upwards [] with r
  rw [norm_mul, norm_div]
  exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hv) (hden r))
    (hAb r) (norm_nonneg _) (div_nonneg (norm_nonneg _) (sub_pos.mpr hv).le)

end WP.V5.Spectral.ActualResolvent
