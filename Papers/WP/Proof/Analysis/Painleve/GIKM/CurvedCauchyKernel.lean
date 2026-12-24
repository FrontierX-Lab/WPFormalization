import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-! The diagonal subtraction for an actual regularly parameterized
Cauchy contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Set

/-- In the literal contour parameter the singular part of a Cauchy kernel
is its straight-line kernel. The remainder is bounded using only a chord
lower bound and a Lipschitz bound on the actual parameter derivative. -/
theorem norm_curved_cauchy_sub_straight_le
    (γ δ : ℝ → ℂ) (x s m L : ℝ) (hm : 0 < m) (hL : 0 ≤ L)
    (hDerivative : ∀ t ∈ uIcc x s, HasDerivAt γ (δ t) t)
    (hLipschitz : ∀ t ∈ uIcc x s, ‖δ t - δ s‖ ≤ L * |t - s|)
    (hChord : m * |s - x| ≤ ‖γ s - γ x‖) :
    ‖δ s / (γ s - γ x) - ((s : ℂ) - (x : ℂ))⁻¹‖ ≤ L / m := by
  by_cases he : s = x
  · subst s
    simpa using div_nonneg hL hm.le
  let D := |s - x|
  have hD : 0 < D := abs_pos.mpr (sub_ne_zero.mpr he)
  let G (t : ℝ) := γ t - t • δ s
  have hDist (t : ℝ) (ht : t ∈ uIcc x s) : |t - s| ≤ D := by
    dsimp only [D]
    rcases le_total x s with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [ht.1]
    · rw [uIcc_comm, uIcc_of_le h] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [ht.2]
  have hWithin (t : ℝ) (ht : t ∈ uIcc x s) :
      HasDerivWithinAt G (δ t - δ s) (uIcc x s) t :=
    ((hDerivative t ht).sub (by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (δ s))).hasDerivWithinAt
  have hBound :
      ‖G s - G x‖ ≤ (L * D) * ‖s - x‖ :=
    (convex_uIcc x s).norm_image_sub_le_of_norm_hasDerivWithin_le hWithin
      (fun t ht => (hLipschitz t ht).trans (mul_le_mul_of_nonneg_left (hDist t ht) hL))
      left_mem_uIcc right_mem_uIcc
  have hNum : ‖δ s * ((s : ℂ) - (x : ℂ)) - (γ s - γ x)‖ ≤ L * D ^ 2 := by
    have heq : δ s * ((s : ℂ) - (x : ℂ)) - (γ s - γ x) = -(G s - G x) := by
      dsimp [G]
      ring
    rw [heq, norm_neg]
    convert hBound using 1
    rw [Real.norm_eq_abs]
    change L * D ^ 2 = L * D * D
    ring
  have hΓ : 0 < ‖γ s - γ x‖ := (mul_pos hm hD).trans_le hChord
  have hΓ₀ : γ s - γ x ≠ 0 := norm_pos_iff.mp hΓ
  have hΔ : (s : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne he)
  rw [← one_div, div_sub_div _ _ hΓ₀ hΔ, mul_one, norm_div, norm_mul, ← ofReal_sub,
    norm_real, Real.norm_eq_abs]
  apply (div_le_iff₀ (mul_pos hΓ hD)).mpr
  rw [← ofReal_sub] at hNum
  calc
    _ ≤ L * D ^ 2 := hNum
    _ = (L / m) * (m * D * D) := by field_simp [hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hChord hD.le)
      (div_nonneg hL hm.le)

end WP.Analysis.PainleveCauchyActual
