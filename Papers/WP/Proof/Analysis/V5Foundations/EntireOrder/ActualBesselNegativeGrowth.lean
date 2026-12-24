import Papers.WP.Proof.Analysis.BesselBranches
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-! An actual negative-axis lower bound follows term by term from the
factorial series and the proved cosine-hyperbolic series. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsEntireOrderProof
open WP Set Filter
open scoped Topology

lemma a_negative_hasSum (R:ℝ) :
    HasSum (fun n:ℕ =>  R^n/(n.factorial:ℝ)^2) (a (-R)) := by
  convert derivX_hasSum_real (-R) using 1
  funext n
  simp only [← mul_pow,neg_mul_neg,one_mul]

lemma a_negative_mono (s t:ℝ) (hs:0 ≤ s) (hst:s ≤ t) : a (-s) ≤ a (-t) := by
  rw [← (a_negative_hasSum s).tsum_eq, ← (a_negative_hasSum t).tsum_eq]
  apply Summable.tsum_le_tsum _ (a_negative_hasSum s).summable (a_negative_hasSum t).summable
  intro n
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst n) (sq_nonneg _)

lemma a_negative_ge_cosh (R:ℝ) (hR:0 ≤ R) : Real.cosh (Real.sqrt R) ≤ a (-R) := by
  rw [← (Real.hasSum_cosh (Real.sqrt R)).tsum_eq,← (a_negative_hasSum R).tsum_eq]
  apply Summable.tsum_le_tsum _ (Real.hasSum_cosh (Real.sqrt R)).summable
    (a_negative_hasSum R).summable
  intro n
  have hfac : (n.factorial:ℝ)^2  ≤  ((2*n).factorial:ℝ) := by
    have h := Nat.le_of_dvd (Nat.factorial_pos (n+n)) (Nat.factorial_mul_factorial_dvd_factorial_add n n)
    have hc : (n.factorial:ℝ)*(n.factorial:ℝ)  ≤  ((n+n).factorial:ℝ) := by exact_mod_cast h
    simpa only [two_mul,pow_two] using hc
  rw [pow_mul,Real.sq_sqrt hR]
  exact div_le_div_of_nonneg_left (pow_nonneg hR n) (sq_pos_of_pos (by positivity)) hfac

lemma a_negative_exp_lower (R:ℝ) (hR:0 ≤ R) : Real.exp (Real.sqrt R)/2 ≤ a (-R) := by
  apply le_trans _ (a_negative_ge_cosh R hR)
  rw [Real.cosh_eq]
  have hp := Real.exp_pos (-Real.sqrt R)
  linarith

end WP.V5.FoundationsEntireOrderProof
