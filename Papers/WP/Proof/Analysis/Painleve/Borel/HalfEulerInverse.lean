import Papers.WP.Proof.Analysis.Painleve.Borel.QuadraticRadialAverage

/-! A true bounded analytic right inverse of z d/dz - 1/2, constructed from
an ordinary unit-interval integral and Mathlib's removable divided difference. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open scoped Topology

/-- Actual analytic inverse; its multiplier on z^n is 1/(n-1/2). -/
def halfEulerInverse (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -2 * f 0 + 2 * z * quadraticRadialAverage (dslope f 0) z

lemma dslope_analyticOnNhd {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (dslope f 0) U :=
  ((Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hf.differentiableOn).analyticOnNhd hU

lemma halfEulerInverse_analytic {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : 0 ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (halfEulerInverse f) U := by
  exact analyticOnNhd_const.add ((analyticOnNhd_const.mul analyticOnNhd_id).mul
    (quadraticRadialAverage_analytic hU hcv h0 (dslope_analyticOnNhd hU h0 hf)))

lemma halfEulerInverse_deriv {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : 0 ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    deriv (halfEulerInverse f) z = 2 * quadraticRadialAverage (dslope f 0) z +
      2 * z * deriv (quadraticRadialAverage (dslope f 0)) z := by
  have ha := quadraticRadialAverage_analytic hU hcv h0 (dslope_analyticOnNhd hU h0 hf)
  have hd := (((hasDerivAt_id z).const_mul (2 : ℂ)).mul
    (ha z hz).differentiableAt.hasDerivAt).const_add (-2 * f 0)
  change deriv (fun w => -2 * f 0 + 2 * w * quadraticRadialAverage (dslope f 0) w) z = _
  simpa only [Pi.mul_apply, one_mul, mul_one, id_eq] using hd.deriv

/-- The exact Euler equation holds at every point, including the origin. -/
theorem halfEulerInverse_equation {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : 0 ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    z * deriv (halfEulerInverse f) z - (1 / 2 : ℂ) * halfEulerInverse f z = f z := by
  have hA := quadraticRadialAverage_euler_identity hU hcv h0 (dslope_analyticOnNhd hU h0 hf) hz
  have hS : z * dslope f 0 z = f z - f 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
  rw [halfEulerInverse_deriv hU hcv h0 hf hz]
  unfold halfEulerInverse
  linear_combination z * hA + hS

lemma halfEulerInverse_zero (f : ℂ → ℂ) : halfEulerInverse f 0 = -2 * f 0 := by
  simp only [halfEulerInverse, mul_zero, zero_mul, add_zero]

/-- Schwarz's lemma gives a uniform, radius-independent bound of 6 for this
actual inverse on bounded holomorphic functions. -/
theorem halfEulerInverse_norm_le {ρ M : ℝ} (hρ : 0 < ρ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ))
    (hbound : ∀ z ∈ ball (0 : ℂ) ρ, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) : ‖halfEulerInverse f z‖ ≤ 6 * M := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hbound 0 h0)
  have hmaps : MapsTo f (ball (0 : ℂ) ρ) (closedBall (f 0) (2 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hbound w hw, hbound 0 h0])
  have hI : ‖quadraticRadialAverage (dslope f 0) z‖ ≤ 2 * M / ρ := by
    unfold quadraticRadialAverage
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 2 * M / ρ)
      (f := fun t : ℝ => dslope f 0 ((t : ℂ) ^ 2 * z))
      (fun t ht => Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hmaps
        (quadratic_fraction_mem (convex_ball _ _) h0 hz
          (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht)))
    simpa using h
  have hnorm : ‖z‖ ≤ ρ := (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < ρ).le
  calc
    ‖halfEulerInverse f z‖ ≤ ‖(-2 : ℂ) * f 0‖ +
        ‖(2 : ℂ) * z * quadraticRadialAverage (dslope f 0) z‖ := norm_add_le _ _
    _ = 2 * ‖f 0‖ + 2 * ‖z‖ * ‖quadraticRadialAverage (dslope f 0) z‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_two]
    _ ≤ 2 * M + 2 * ‖z‖ * (2 * M / ρ) := by gcongr; exact hbound 0 h0
    _ ≤ 2 * M + 2 * ρ * (2 * M / ρ) := by gcongr
    _ = 6 * M := by field_simp; ring

end WP.Analysis.PainleveBorel
