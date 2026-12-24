import Papers.WP.Proof.Local.MarkedBlockStep
import Mathlib.Tactic.Linarith

/-! Sum adjacent increments from the singleton scale to a given block. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def blockChain (F : ℕ → ℝ) (m K : ℕ) (A : ℝ) : Prop :=
  ∀ k d : ℕ, k + d = K → blockStep F m d (A * (9/10:ℝ)^k)

theorem blockChain.approx {F : ℕ → ℝ} {m K : ℕ} {A : ℝ} (h : blockChain F m K A)
    (hA : 0 ≤ A) {i : ℕ} (hi : i < m) (k d : ℕ) (hk : k + d = K) :
    |F i - F (blockBase d i)| ≤ 320 * (A * (9/10:ℝ)^k) := by
  induction d generalizing k with
  | zero => simp only [blockBase, pow_zero, Nat.div_one, mul_one, sub_self, abs_zero]; positivity
  | succ d ih =>
    have hk' : k + 1 + d = K := by omega
    have hj := (h _ _ hk').jump (by positivity) hi
    refine (abs_sub_le _ _ _).trans ((add_le_add (ih _ hk') hj).trans ?_)
    rw [pow_succ]
    linarith only [show 0 ≤ A * (9/10:ℝ)^k by positivity]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
