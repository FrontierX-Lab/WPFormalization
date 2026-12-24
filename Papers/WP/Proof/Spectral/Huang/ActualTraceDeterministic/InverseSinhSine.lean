import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.HalfIntegerCotangent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exact sine transform of the unscaled inverse Abel denominator. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory

set_option maxHeartbeats 2000000 in
-- The complex Laplace calculation normalizes real and imaginary parts inside the integral.
private theorem laplace_sine_row (s r : ℝ) (hs : 0 < s) :
    let f (u : ℝ) := Real.exp (-s*u)*Real.sin (r*u)
    IntegrableOn f (Ioi 0) volume ∧ (∫ u in Ioi 0, f u) = r/(s^2+r^2) := by
  intro f
  let μ := volume.restrict (Ioi (0:ℝ))
  let a : ℂ := ((-s:ℝ):ℂ)+(r:ℂ)*Complex.I
  have ha : a.re < 0 := by simp [a,Complex.mul_re,hs]
  have hiE : Integrable (fun u : ℝ => Real.exp (-s*u)) μ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hSin : Continuous (fun u : ℝ => Real.sin (r*u)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hi : Integrable f μ := by
    apply hiE.mul_bdd hSin.aestronglyMeasurable
    exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hZ : Integrable (fun u : ℝ => Complex.exp (a*u)) μ := integrableOn_exp_mul_complex_Ioi ha 0
  have h := congrArg Complex.im (integral_exp_mul_complex_Ioi ha 0)
  change RCLike.im (∫ u : ℝ, Complex.exp (a*u) ∂μ) = _ at h
  rw [← integral_im hZ] at h
  have hN : (-Complex.exp (a*(↑(0:ℝ)))/a).im = r/(s^2+r^2) := by
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    rw [Complex.div_im,Complex.normSq_apply]
    simp [a,Complex.mul_re,Complex.mul_im,pow_two,neg_div]
  refine ⟨hi,?_⟩
  calc
    _ = ∫ u : ℝ, (Complex.exp (a*u)).im ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      unfold f
      rw [Complex.exp_im]
      simp [a,Complex.mul_re,Complex.mul_im]
    _ = _ := h.trans hN

set_option maxHeartbeats 2000000 in
-- The summability comparison normalizes casts, squares, and reciprocal inequalities.
private theorem half_integer_square_inv_summable :
    Summable (fun j : ℕ => (((j:ℝ)+1/2)^2)⁻¹) := by
  have hP : Summable (fun j : ℕ => ((j:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hC : Summable (fun j : ℕ => (4:ℝ)*(((j+1:ℕ):ℝ)^2)⁻¹) :=
    ((summable_nat_add_iff (f:=fun j : ℕ => ((j:ℝ)^2)⁻¹) 1).2 hP).mul_left _
  apply hC.of_nonneg_of_le (fun _ => by positivity)
  intro j
  have hJ : (((j+1:ℕ):ℝ)) ≤ 2*((j:ℝ)+1/2) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
  calc
    _ = 4 / (2*((j:ℝ)+1/2))^2 := by
      have hj : (j:ℝ)+1/2 ≠ 0 := (by positivity : 0 < (j:ℝ)+1/2).ne'
      field_simp [hj]
      norm_num
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hJ 2)

set_option maxHeartbeats 2000000 in
-- The moment formula uses both rescaled integrability and the half-line substitution.
private theorem scaled_first_exp_moment (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => u*Real.exp (-s*u)) (Ioi 0) volume ∧
      (∫ u in Ioi 0, u*Real.exp (-s*u)) =
        s⁻¹^2 * ∫ u in Ioi 0, u*Real.exp (-u) := by
  let F (u : ℝ) := u*Real.exp (-u)
  have hf : IntegrableOn F (Ioi 0) volume := by
    simpa only [F,Real.rpow_one,neg_one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=1)
        (by norm_num) (by norm_num) (by norm_num))
  have hi := (integrableOn_Ioi_comp_mul_left_iff F 0 hs).mpr (by simpa only [mul_zero] using hf)
  have hEq (u : ℝ) : u*Real.exp (-s*u) = s⁻¹*F (s*u) := by
    unfold F
    have hCancel : s⁻¹*(s*u) = u := by rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
    rw [neg_mul,← mul_assoc,hCancel]
  have hJ : IntegrableOn (fun u : ℝ => s⁻¹*F (s*u)) (Ioi 0) volume := hi.const_mul _
  refine ⟨hJ.congr_fun (fun u _ => (hEq u).symm) measurableSet_Ioi,?_⟩
  simp_rw [hEq,integral_const_mul,integral_comp_mul_left_Ioi F 0 hs,mul_zero,smul_eq_mul]
  change s⁻¹*(s⁻¹*(∫ u in Ioi 0, F u)) = s⁻¹^2 * ∫ u in Ioi 0, F u
  ring

set_option maxHeartbeats 2000000 in
-- Identifying the geometric series requires normalizing the exponential and hyperbolic factors.
private theorem damped_sine_series (r u : ℝ) (hu : 0 < u) :
    (∑' j : ℕ, Real.exp (-((j:ℝ)+1/2)*u)*Real.sin (r*u)) =
      (1/2)*(Real.sin (r*u)/Real.sinh (u/2)) := by
  have hFactor (j : ℕ) :
      Real.exp (-((j:ℝ)+1/2)*u)*Real.sin (r*u) =
        (Real.exp (-u))^j * (Real.exp (-u/2)*Real.sin (r*u)) := by
    rw [← Real.exp_nat_mul]
    rw [show -((j:ℝ)+1/2)*u = (j:ℝ)*(-u)+(-u/2) by ring, Real.exp_add]
    ring
  simp_rw [hFactor]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))]
  have hDen : 1-Real.exp (-u) = Real.exp (-u/2)*(2*Real.sinh (u/2)) := by
    rw [Real.sinh_eq]
    have h₁ := Real.exp_add (-u/2) (u/2)
    have h₂ := Real.exp_add (-u/2) (-(u/2))
    rw [show -u/2+u/2 = 0 by ring,Real.exp_zero] at h₁
    rw [show -u/2+-(u/2) = -u by ring] at h₂
    linear_combination h₁-h₂
  rw [hDen]
  have hs : Real.sinh (u/2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hu)).ne'
  field_simp [(Real.exp_pos _).ne',hs]

set_option maxHeartbeats 2000000 in
-- The series-to-integral interchange uses a summable absolute bound and exact row integrals.
/-- The signed sine transform, with the exact π normalization and no
positivity constraint on the real frequency. -/
theorem integral_sine_div_sinh_half (r : ℝ) :
    (∫ u in Ioi 0, Real.sin (r*u)/Real.sinh (u/2)) = Real.pi*Real.tanh (Real.pi*r) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let s (j : ℕ) : ℝ := (j:ℝ)+1/2
  let f (j : ℕ) (u : ℝ) := Real.exp (-s j*u)*Real.sin (r*u)
  let C := ∫ u in Ioi 0, u*Real.exp (-u)
  have hs (j : ℕ) : 0 < s j := by unfold s; positivity
  have hi (j : ℕ) : Integrable (f j) μ := (laplace_sine_row (s j) r (hs j)).1
  have hDom (j : ℕ) :
      (∫ u, ‖f j u‖ ∂μ) ≤ |r| * C*(s j^2)⁻¹ := by
    have hI := scaled_first_exp_moment (s j) (hs j)
    have hProd : Integrable (fun u : ℝ => |r| * (u*Real.exp (-s j*u))) μ := hI.1.const_mul _
    calc
      _ ≤ ∫ u, |r| * (u*Real.exp (-s j*u)) ∂μ := by
        apply integral_mono_ae (hi j).norm hProd
        filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with u hu
        unfold f
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        have h : |Real.sin (r*u)| ≤ |r*u| := Real.abs_sin_le_abs
        rw [abs_mul,abs_of_pos (show 0 < u from hu)] at h
        exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)
      _ = _ := by
        rw [integral_const_mul,hI.2,inv_pow]
        dsimp [C]
        ring
  have hSum : Summable (fun j : ℕ => ∫ u, ‖f j u‖ ∂μ) :=
    ((half_integer_square_inv_summable).mul_left (|r| * C)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) hDom
  calc
    _ = 2 * ∫ u, ∑' j : ℕ, f j u ∂μ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change Real.sin (r*u)/Real.sinh (u/2) =
        2*(∑' j : ℕ, Real.exp (-((j:ℝ)+1/2)*u)*Real.sin (r*u))
      rw [damped_sine_series r u hu]
      ring
    _ = 2 * ∑' j : ℕ, r/(((j:ℝ)+1/2)^2+r^2) := by
      rw [← integral_tsum_of_summable_integral_norm hi hSum]
      congr 1
      exact tsum_congr (fun j => (laplace_sine_row (s j) r (hs j)).2)
    _ = _ := half_integer_cotangent_sum r

end WP.V5.Spectral.ActualTraceDeterministic
