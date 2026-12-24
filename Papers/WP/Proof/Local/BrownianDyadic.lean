import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! A telescoping estimate with an error of order step length times
the increment of an auxiliary quantity. Equal bisections remove the
error exactly in the limit, without any regularity assumption. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped NNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull.BrownianEstimates

theorem telescope {s t : ℝ≥0} (hst : s ≤ t) (X Y M : ℝ≥0 → ℝ) (C : ℝ)
    (h : ∀ a b : ℝ≥0, s ≤ a → a ≤ b → b ≤ t →
      X b + (Y b - Y a) ≤ X a + C * ((b : ℝ) - a) * (M a - M b)) :
    X t + (Y t - Y s) ≤ X s := by
  have aux (n : ℕ) (a b : ℝ≥0) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      X b + (Y b - Y a) ≤
        X a + (1 / 2 : ℝ) ^ n * (C * ((b : ℝ) - a) * (M a - M b)) := by
    induction n generalizing a b with
    | zero => simpa using h a b ha hab hb
    | succ n ih =>
      let m : ℝ≥0 := ⟨((a : ℝ) + b) / 2, by positivity⟩
      have hm : (m : ℝ) = ((a : ℝ) + b) / 2 := rfl
      have ham : a ≤ m := show (a : ℝ) ≤ m from by linarith [show (a : ℝ) ≤ b from hab]
      have hmb : m ≤ b := show (m : ℝ) ≤ b from by linarith [show (a : ℝ) ≤ b from hab]
      have h₁ := ih a m ha ham (hmb.trans hb)
      have h₂ := ih m b (ha.trans ham) hmb hb
      rw [hm] at h₁ h₂
      rw [pow_succ]
      linear_combination h₁ + h₂
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hh := tendsto_const_nhds (x := X s) |>.add
    (hz.mul_const (C * ((t : ℝ) - s) * (M s - M t)))
  simpa using ge_of_tendsto hh (Eventually.of_forall fun n => aux n s t le_rfl hst le_rfl)

end WP.V5.Local.ConformalWitness.AnchoredHull.BrownianEstimates
