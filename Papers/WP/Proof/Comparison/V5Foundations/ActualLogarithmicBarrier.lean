import Papers.WP.Proof.Comparison.V5Foundations.ActualBarrierDefect
/-! A single numerical barrier constant for every actual closed-parameter
comparison walk. The potential budget is internal, not a supplied estimate. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsBarrierProof
open Set
open WP.V5.Task2.Foundations

lemma actual_logarithmic_barrier_budget (z n : ℕ) :
    2*((2:ℝ)^z+(n:ℝ)*(2:ℝ)^26) ≤
      Real.rpow 2 ((z:ℝ)+28+28*Real.log ((n:ℝ)+1)) := by
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hnp : 0 < (n:ℝ)+1 := by positivity
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  have hgrowth : (n:ℝ)+1 ≤ Real.rpow 2 (28*Real.log ((n:ℝ)+1)) := by
    rw [Real.rpow_eq_pow,Real.rpow_def_of_pos (by norm_num)]
    calc _ = Real.exp (Real.log ((n:ℝ)+1)) := (Real.exp_log hnp).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hfactor : Real.rpow 2 ((z:ℝ)+28+28*Real.log ((n:ℝ)+1)) =
      (2:ℝ)^z*(2:ℝ)^28*Real.rpow 2 (28*Real.log ((n:ℝ)+1)) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast,
      show (2:ℝ)^(28:ℝ) = (2:ℝ)^28 from Real.rpow_natCast _ _]
  rw [hfactor]
  have hz : (1:ℝ) ≤ 2^z := one_le_pow₀ (by norm_num)
  have hzn : (n:ℝ)*(2:ℝ)^26 ≤ (2:ℝ)^z*((n:ℝ)*(2:ℝ)^26) :=
    le_mul_of_one_le_left (by positivity) hz
  calc _ ≤ 2*((2:ℝ)^z+(2:ℝ)^z*((n:ℝ)*(2:ℝ)^26)) := by linarith
       _ = (2:ℝ)^z*(2+2*(n:ℝ)*(2:ℝ)^26) := by ring
       _ ≤ (2:ℝ)^z*((2:ℝ)^28*((n:ℝ)+1)) := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         norm_num
         nlinarith
       _ = (2:ℝ)^z*(2:ℝ)^28*((n:ℝ)+1) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hgrowth (by positivity)

theorem logarithmic_zero_barrier_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ Y ∈ Icc (0:ℝ) y₀, ∀ x : ComparisonState,
      1/2 ≤ linearBarrierSurvival Y x.rank
        ((x.zeroCount:ℝ)+C+C*Real.log ((x.rank:ℝ)+1)) x := by
  refine ⟨28,by norm_num,?_⟩
  intro Y hY x
  have hd := actual_barrier_defect Y hY x.rank
    ((x.zeroCount:ℝ)+28+28*Real.log ((x.rank:ℝ)+1)) x
  have hp : 0 < Real.rpow 2 ((x.zeroCount:ℝ)+28+28*Real.log ((x.rank:ℝ)+1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hsmall : ((2:ℝ)^x.zeroCount+(x.rank:ℝ)*(2:ℝ)^26)/
      Real.rpow 2 ((x.zeroCount:ℝ)+28+28*Real.log ((x.rank:ℝ)+1)) ≤ 1/2 := by
    apply (div_le_iff₀ hp).mpr
    have h := actual_logarithmic_barrier_budget x.zeroCount x.rank
    nlinarith
  linarith

end WP.V5.FoundationsBarrierProof
