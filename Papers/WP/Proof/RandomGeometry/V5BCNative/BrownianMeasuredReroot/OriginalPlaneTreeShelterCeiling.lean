import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingGain
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeClipUniform

/-! Keep the reversed branch below a sufficiently high linear ceiling.
The reflection bound costs only half its prescribed mass. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def allowance (ε : ℝ) : ℝ := ε / (2 * 1024 ^ 2)

theorem allowance_pos {ε : ℝ} (he : 0 < ε) : 0 < allowance ε := by
  unfold allowance
  positivity

theorem choose_ceiling {b : ℝ} (hb : 0 < b) :
    ∃ M : ℤ, 1 ≤ M ∧ 4 ≤ b * (M : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 / b))
  obtain ⟨h₀, h₁⟩ := max_lt_iff.mp hn
  refine ⟨n, by exact_mod_cast h₀.le, ?_⟩
  rw [Int.cast_natCast]
  have h := (div_lt_iff₀ hb).mp h₁
  exact h.le.trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (by nlinarith only [h₀]) hb.le))

variable {M x y : ℤ} {b ε : ℝ}

theorem ceiling_loss (hy : 0 < y) (hx : x ≤ 4000000 * y)
    (hm : 1 ≤ M) (he : 4 ≤ b * (M : ℝ) ^ 2) :
    amount (fun t => floorLabel (dual t) (-x) ≤ -((M + 4000000) * y)) ≤
      b / (y : ℝ) ^ 2 := by
  rw [amount_dual (fun t => floorLabel t (-x) ≤ -((M + 4000000) * y)),
    amount_hit, sub_neg_eq_add]
  have hM : 0 < M := by omega
  have ht : M * y ≤ -x + (M + 4000000) * y := by nlinarith only [hx]
  have hp := (mul_pos hM hy).trans_le ht
  rw [hit_formula hp.le]
  have h₁ : (M : ℝ) * y ≤ -x + ((M : ℝ) + 4000000) * y := by exact_mod_cast ht
  have h₂ : 0 < -(x : ℝ) + (M + (4000000 : ℝ)) * y := by exact_mod_cast hp
  push_cast
  refine le_trans (b := 4 / (((M : ℝ) * y) ^ 2)) ?_ ?_
  · refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [mul_pow, ← div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  exact he

theorem keep_ceiling {P : Forest → Prop} (hy : 0 < y) (hx : x ≤ 4000000 * y)
    (he : 0 < ε) (hm : 1 ≤ M) (hb : 4 ≤ allowance ε * (M : ℝ) ^ 2)
    (hp : ε / (1024 * y : ℝ) ^ 2 ≤ amount P) :
    allowance ε * rate y ≤
      amount (fun t => P t ∧ -((M + 4000000) * y) < floorLabel (dual t) (-x)) := by
  have ht := ceiling_loss hy hx hm hb
  have hu := amount_union (R := P)
    (P := fun t => P t ∧ -((M + 4000000) * y) < floorLabel (dual t) (-x))
    (Q := fun t => floorLabel (dual t) (-x) ≤ -((M + 4000000) * y))
    (fun t h => (lt_or_ge (-((M + 4000000) * y)) (floorLabel (dual t) (-x))).imp_left
      fun h' => ⟨h, h'⟩)
  have h₀ : 0 ≤ ε / (y : ℝ) ^ 2 := by positivity
  unfold allowance rate at *
  rw [mul_pow] at hp
  simp only [div_eq_mul_inv, mul_inv_rev] at hp ht h₀ ⊢
  linarith only [hp, ht, hu, h₀]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
