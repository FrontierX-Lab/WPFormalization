import Mathlib.Analysis.SpecificLimits.Normed

/-! Integer blocks on the actual preorder list, ending at single vertices. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def blockBase (d i : ℕ) := i / 32 ^ d * 32 ^ d

theorem block_le (d i : ℕ) : blockBase d i ≤ i := Nat.div_mul_le_self _ _

theorem block_lt_next (d i : ℕ) : i < blockBase d i + 32 ^ d := by
  have h : 0 < (32:ℕ)^d := by positivity
  have he := Nat.div_add_mod i (32 ^ d)
  rw [mul_comm] at he
  unfold blockBase
  have := Nat.mod_lt i h
  omega

theorem block_succ (d i : ℕ) :
    blockBase (d+1) i = (i / 32 ^ d / 32 * 32) * 32 ^ d := by
  rw [blockBase,pow_succ,← Nat.div_div_eq_div_mul,mul_assoc,mul_comm 32]

def blockStep (F : ℕ → ℝ) (m d : ℕ) (a : ℝ) : Prop :=
  ∀ i : ℕ, (i + 1) * 32 ^ d < m → |F ((i+1) * 32 ^ d) - F (i * 32 ^ d)| ≤ a

theorem blockStep.add {F : ℕ → ℝ} {m d : ℕ} {a : ℝ} (h : blockStep F m d a)
    (j r : ℕ) (he : (j + r) * 32 ^ d < m) :
    |F ((j+r) * 32 ^ d) - F (j * 32 ^ d)| ≤ r * a := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hg : (j+r) * 32 ^ d < m := lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.le_succ _) _)) he
    refine (abs_sub_le _ _ _).trans ((add_le_add (h (j+r) he) (ih hg)).trans ?_)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]

theorem blockStep.jump {F : ℕ → ℝ} {m d i : ℕ} {a : ℝ} (h : blockStep F m d a)
    (ha : 0 ≤ a) (hi : i < m) :
    |F (blockBase d i) - F (blockBase (d+1) i)| ≤ 32 * a := by
  let j := i / 32 ^ d
  have hm : j/32 * 32 + j%32 = j := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have he : (j/32 * 32 + j%32) * 32 ^ d < m := by
    rw [hm]
    exact (block_le d i).trans_lt hi
  have hh := h.add _ _ he
  rw [hm] at hh
  rw [block_succ]
  exact hh.trans (mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Nat.mod_lt j (by decide : 0 < 32)).le) ha)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
