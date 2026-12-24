import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReachStep
import Batteries.Tactic.OpenPrivate

/-! A small loss in the middle offspring of the ternary random walk
absorbs the second difference of the negative power. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private Boltzmann.ratio from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineFirst

variable {x : ℤ} {p M : ℝ}

theorem spine_second (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x) :
    spineFactor p (x - 1) + spineFactor p x + spineFactor p (x + 1) ≤
      (3 + 2 * p / (x : ℝ) ^ 2) * spineFactor p x := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  have h₁ := Boltzmann.ratio hp hp' hx.le (show 0 ≤ x - 1 by omega)
  have h₂ := Boltzmann.ratio hp hp' hx.le (show 0 ≤ x + 1 by omega)
  push_cast at h₁ h₂
  rw [sub_add_cancel, show ((x : ℝ) + 1) / x - 1 = 1 / x by field_simp; ring] at h₁
  rw [show ((x : ℝ) + 1) / (x + 1 + 1) - 1 = -(1 / (x + 2)) by field_simp; ring] at h₂
  have h₃ : 1 / (x : ℝ) - 1 / (x + 2) ≤ 2 / (x : ℝ) ^ 2 := by
    field_simp
    linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg hp (factor_pos (p := p) hx.le).le)
  simp only [div_eq_mul_inv] at h₁ h₂ h₄ ⊢
  linarith only [h₁, h₂, h₄]

theorem demand_child_sum {n : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x) (hm : 0 ≤ M)
    (hl : demand n (x - 1) false ≤ M * spineFactor p (x - 1))
    (hc : demand n x true ≤
      (1 - 2 * p / (x : ℝ) ^ 2) * (M * spineFactor p x))
    (hr : demand n (x + 1) false ≤ M * spineFactor p (x + 1)) :
    demand n (x - 1) false + demand n x true + demand n (x + 1) false ≤
      3 * (M * spineFactor p x) := by
  linarith only [hl, hc, hr, mul_le_mul_of_nonneg_left (spine_second hp hp' hx) hm]

theorem demand_advance {n : ℕ} {locked : Bool} (hx : 0 < x)
    (hs : demand n (x - 1) false + demand n x true + demand n (x + 1) false ≤
      3 * (M * spineFactor p x))
    (hf : demand n x false ≤ M * spineFactor p x) {d : ℝ}
    (ha : allowance n x locked ≤ 6 - 12 * d) :
    demand (n + 1) x locked ≤ (1 - d) * (M * spineFactor p x) := by
  have hab : 0 ≤ allowance n x locked := Finset.sum_nonneg fun _ _ => restricted_nonneg _ _
  have h₀ := mul_le_mul ha hf (demand_nonneg _ _ _) (hab.trans ha)
  linarith only [demand_step hx n locked, h₀, hs]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
