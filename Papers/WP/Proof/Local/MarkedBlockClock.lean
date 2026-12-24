import Papers.WP.Proof.Local.MarkedBlockEvent

/-! Translate block increments to the normalized rank clock. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def rankWidth (J k : ℕ) : ℝ := 1 / (((J:ℝ) + 1) * 32^k)

theorem rankWidth_pos (J k : ℕ) : 0 < rankWidth J k := by unfold rankWidth; positivity

theorem rankWidth_gap {w : Word} {i j J k d : ℕ}
    (hm : w.length ≤ J * 32 ^ (k + d)) (hi : i < w.length) (hj : j < w.length)
    (he : dist (rankTime w i) (rankTime w j) ≤ rankWidth J k) :
    j ≤ i + 32 ^ d := by
  have hw : 0 < (w.length:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hi
  rw [Subtype.dist_eq,Real.dist_eq,rankTime_val _ _ hi.le,rankTime_val _ _ hj.le,
    ← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw] at he
  have hl : rankWidth J k * w.length ≤ 32 ^ d := by
    rw [rankWidth,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    have h₁ : (w.length:ℝ) ≤ J * (32:ℝ) ^ (k + d) := by exact_mod_cast hm
    refine h₁.trans ?_
    rw [pow_add, ← mul_assoc, mul_comm ((32:ℝ)^d)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  have hh := (abs_le.mp (he.trans hl)).1
  exact_mod_cast (show (j:ℝ) ≤ i + (32:ℝ)^d by linarith)

theorem chainEvent_rank {J N k : ℕ} {A : ℝ} {t : FiniteTree} (ha : 0 ≤ A)
    (h : t ∈ chainEvent N A)
    (hm : (ordinaryMarkedWordReadout t).length ≤ J * 32 ^ meshDepth N) (hk : k ≤ meshDepth N)
    {i j : ℕ} (hi : i < (ordinaryMarkedWordReadout t).length)
    (hj : j < (ordinaryMarkedWordReadout t).length)
    (he : dist (rankTime (ordinaryMarkedWordReadout t) i)
      (rankTime (ordinaryMarkedWordReadout t) j) ≤ rankWidth J k) :
    |rankValue N t i - rankValue N t j| ≤ 641 * (A * (9/10:ℝ)^k) := by
  have hd := Nat.add_sub_of_le hk
  rw [← hd] at hm
  rcases le_total i j with h₁|h₁
  · exact blockChain.modulus_le h ha hj h₁ hd (rankWidth_gap hm hi hj he)
  rw [abs_sub_comm]
  rw [dist_comm] at he
  exact blockChain.modulus_le h ha hi h₁ hd (rankWidth_gap hm hj hi he)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
