import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeSteinError

/-! Compare a bridge projection with its Gaussian characteristic function
by integrating its characteristic differential equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
local notation "N" => ((2 * m + 1 : ℕ) : ℝ)
local notation "M" => (Fintype.card (OddBridge m) : ℝ)

private def weight (v t : ℝ) : ℂ := Complex.exp (((t ^ 2 - 1) * v / 2 : ℝ) : ℂ)

private theorem deriv_weight (v t : ℝ) :
    HasDerivAt (weight v) (weight v t * (t * v)) t := by
  have h := (((((hasDerivAt_id' t).pow 2).sub_const 1).mul_const v).div_const 2)
  convert h.ofReal_comp.cexp using 1
  · rfl
  unfold weight
  simp only [Pi.pow_apply]
  push_cast
  ring

private theorem weight_bound (v t : ℝ) (hv : 0 ≤ v) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ‖weight v t‖ ≤ 1 := by
  rw [weight, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_one₀ ht.1 ht.2.le)) hv) (by norm_num)

private theorem deriv_phase (x t : ℝ) :
    HasDerivAt (fun u => phase u x) (Complex.I * (x • phase t x)) t := by
  convert (((hasDerivAt_id' t).mul_const x).ofReal_comp.mul_const Complex.I).cexp using 1
  · rfl
  rw [phase, Complex.real_smul]
  push_cast
  ring

private def profile (a : Slot → ℝ) (t : ℝ) : ℂ :=
  weight (energy a) t * ∑ w : OddBridge m, phase t (projection a w)

private def residual (a : Slot → ℝ) (t : ℝ) : ℂ :=
  weight (energy a) t * Complex.I *
    ((∑ w : OddBridge m, projection a w • phase t (projection a w)) -
      energy a • ∑ w : OddBridge m, phaseSlope t (projection a w))

private theorem deriv_profile (a : Slot → ℝ) (t : ℝ) :
    HasDerivAt (profile a) (residual a t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun (w : OddBridge m) _ => deriv_phase (projection a w) t)
  convert (deriv_weight (energy a) t).mul h using 1
  · rfl
  unfold residual phaseSlope
  rw [← Finset.mul_sum, ← Finset.mul_sum, Complex.real_smul]
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(weight (energy a) t * (energy a) * t *
    (∑ w : OddBridge m, phase t (projection a w))) * hi

/-- The characteristic function evaluated at a linear form, under the uniform bridge. -/
def projectionChar (a : Slot → ℝ) : ℂ :=
  (∑ w : OddBridge m, phase 1 (projection a w)) / (M : ℂ)

theorem projectionChar_bound (hm : 0 < m) (a : Slot → ℝ) (ha : ∑ i, a i = 0)
    {b : ℝ} (hb : ∀ i, |a i| ≤ b) (hb₁ : 4 * b ≤ 1) :
    ‖projectionChar a - Complex.exp ((-energy a / 2 : ℝ) : ℂ)‖ ≤
      16 * N * b ^ 3 + 3 * energy a / N := by
  have h : ‖profile a 1 - profile a 0‖ ≤ M * (16 * N * b ^ 3 + 3 * energy a / N) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (deriv_profile a t).hasDerivWithinAt)
    intro t ht
    rw [residual, norm_mul, norm_mul, Complex.norm_I, mul_one]
    apply (mul_le_of_le_one_left (norm_nonneg _) (weight_bound _ _ (energy_nonneg a) ht)).trans
    exact projection_phase_error hm a ha hb hb₁ (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
  have ho : profile a 0 = Complex.exp ((-energy a / 2 : ℝ) : ℂ) * (M : ℂ) := by
    simp [profile, phase, weight]
  have he : profile a 1 = projectionChar a * (M : ℂ) := by
    rw [profile, projectionChar,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
    simp [weight]
  rw [ho, he, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ M), mul_comm _ M] at h
  exact le_of_mul_le_mul_left h (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
