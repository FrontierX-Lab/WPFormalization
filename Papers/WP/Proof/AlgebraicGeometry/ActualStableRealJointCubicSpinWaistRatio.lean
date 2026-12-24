import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistNarrow

/-! Pointwise estimates for the reciprocal of the logarithmic derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_ratio {L E : ℝ} {k : ℤ} {h : ℂ} (hL : 0 < L)
    (hk : k = 1 ∨ k = -1) (hE : E ≤ 1)
    (hb : L * ‖h - k * τ / L‖ ≤ E) (e : ℂ) :
    h ≠ 0 ∧ 2 * ‖(L : ℂ) - k * (τ + e) / h‖ ≤ L * (E + ‖e‖) := by
  have h₀ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hr : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real,Real.norm_of_nonneg hL.le]
  have h₁ : ‖(k : ℂ)‖ = 1 := by rcases hk with rfl|rfl <;> simp
  have hτ : ‖k * τ‖ = 2 * π := by
    rw [norm_mul,h₁,one_mul,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have he : ‖L * h - k * τ‖ ≤ E := by
    nth_rw 1 [← hr] at hb
    rwa [← norm_mul,mul_sub,mul_div_cancel₀ _ h₀] at hb
  have hn : 2 ≤ L * ‖h‖ := by
    have hh := norm_sub_norm_le (k * τ) (L * h)
    rw [hτ,norm_mul,hr,norm_sub_rev] at hh
    linarith only [hh,he,hE,Real.pi_gt_three]
  have hh : h ≠ 0 := by
    intro hz
    rw [hz,norm_zero,mul_zero] at hn
    norm_num at hn
  have he' : ‖L * h - k * (τ + e)‖ ≤ E + ‖e‖ := by
    rw [mul_add,← sub_sub]
    refine (norm_sub_le _ _).trans (add_le_add he ?_)
    rw [norm_mul,h₁,one_mul]
  refine ⟨hh,?_⟩
  calc
    _ ≤ L * ‖h‖ * ‖(L : ℂ) - k * (τ + e) / h‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = L * ‖L * h - k * (τ + e)‖ := by
      rw [mul_assoc,← norm_mul,mul_sub,mul_div_cancel₀ _ hh,mul_comm h (L : ℂ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he' hL.le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
