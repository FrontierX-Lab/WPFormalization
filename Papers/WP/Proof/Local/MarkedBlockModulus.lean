import Papers.WP.Proof.Local.MarkedBlockChain

/-! Compare arbitrary nearby indices by their projections to coarse blocks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

theorem blockStep.near {F : ℕ → ℝ} {m d : ℕ} {a : ℝ} (h : blockStep F m d a)
    (ha : 0 ≤ a) {i j : ℕ} (hj : j < m) (hij : i ≤ j) (hb : j ≤ i + 32 ^ d) :
    |F (blockBase d i) - F (blockBase d j)| ≤ a := by
  have hl : i / 32 ^ d ≤ j / 32 ^ d := Nat.div_le_div_right hij
  have hu : j / 32 ^ d < i / 32 ^ d + 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (32:ℕ)^d)).mpr
    have ht := block_lt_next d i
    unfold blockBase at ht
    rw [add_mul]
    omega
  have he := (block_le d j).trans_lt hj
  unfold blockBase at he ⊢
  rcases (show j / 32 ^ d = i / 32 ^ d ∨ j / 32 ^ d = i / 32 ^ d + 1 by omega) with h₀|h₁
  · rw [h₀, sub_self, abs_zero]
    exact ha
  rw [h₁] at he ⊢
  rw [abs_sub_comm]
  exact h _ he

theorem blockChain.modulus_le {F : ℕ → ℝ} {m K : ℕ} {A : ℝ} (h : blockChain F m K A)
    (hA : 0 ≤ A) {i j : ℕ} (hj : j < m) (hij : i ≤ j)
    {k d : ℕ} (hk : k + d = K) (hb : j ≤ i + 32 ^ d) :
    |F i - F j| ≤ 641 * (A * (9/10:ℝ)^k) := by
  have hl := h.approx hA (hij.trans_lt hj) _ _ hk
  have hr := h.approx hA hj _ _ hk
  rw [abs_sub_comm] at hr
  have hm := (h _ _ hk).near (by positivity) hj hij hb
  refine (abs_sub_le _ _ _).trans ((add_le_add hl ((abs_sub_le _ _ _).trans
    (add_le_add hm hr))).trans ?_)
  linarith only

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
