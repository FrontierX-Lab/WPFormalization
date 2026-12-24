import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringHessian

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem antiSum_smul (n : ℕ) (a : ℚ) (f : ℕ → ℕ → TimeSeries) :
    antiSum n (fun i j => a • f i j) = a • antiSum n f := by
  simp only [antiSum, Finset.smul_sum]

theorem antiSum_lower_right (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    antiSum (n+1) (fun i j => if j=0 then 0 else f i (j-1)) = antiSum n f := by
  rw [antiSum_succ_right]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, add_zero]

theorem antiSum_lower_left (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    antiSum (n+1) (fun i j => if i=0 then 0 else f (i-1) j) = antiSum n f := by
  rw [antiSum_swap, antiSum_lower_right n (fun i j => f j i), antiSum_swap]

theorem antiSum_boundary (n : ℕ) (a : TimeSeries) :
    antiSum (n+1) (fun i j => if i=0 ∧ j=0 then a else 0) = if n=0 then a else 0 := by
  cases n with
  | zero => simp [antiSum]
  | succ n =>
    rw [ite_eq_right (by omega)]
    unfold antiSum
    apply Finset.sum_eq_zero
    intro i hi
    have hn : ¬((i:ℕ)=0 ∧ n+1+1-1-(i:ℕ)=0) := by omega
    exact ite_eq_right hn

theorem antiSum_lowering_coefficients (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    antiSum n (fun i j => (2*(i:ℚ)+3) • f i j) +
      antiSum n (fun i j => (2*(j:ℚ)+3) • f i j) =
      (2*(n:ℚ)+4) • antiSum n f := by
  rw [← antiSum_add, ← antiSum_smul]
  unfold antiSum
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [← add_smul]
  congr 1
  have hn : (2*(i:ℕ)+3)+(2*(n-1-(i:ℕ))+3) = 2*n+4 := by omega
  exact_mod_cast hn

theorem antiSum_weighted_lower_right (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    antiSum (n+1) (fun i j => if j=0 then 0 else (2*(j:ℚ)+1) • f i (j-1)) =
      antiSum n (fun i j => (2*(j:ℚ)+3) • f i j) := by
  rw [antiSum_succ_right]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, add_zero, Nat.cast_add, Nat.cast_one]
  apply congrArg (antiSum n)
  funext i j
  congr 1
  ring

theorem antiSum_weighted_lower_left (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    antiSum (n+1) (fun i j => if i=0 then 0 else (2*(i:ℚ)+1) • f (i-1) j) =
      antiSum n (fun i j => (2*(i:ℚ)+3) • f i j) := by
  rw [antiSum_swap, antiSum_weighted_lower_right n (fun i j => f j i), antiSum_swap]

/-- All Hessian traces lower under string, with the necessary central constant. -/
theorem stringDerivation_virasoroHessian (n : ℕ) :
    stringDerivation (virasoroHessian (n+1)) =
      (2*(n:ℚ)+4) • virasoroHessian n + MvPowerSeries.C (if n=0 then 1 else 0) := by
  simp only [virasoroHessian, antiSum, map_sum]
  change antiSum (n+1) (fun i j => stringDerivation (weightedTauHessian i j)) = _
  simp only [stringDerivation_weightedTauHessian, antiSum_add]
  rw [antiSum_weighted_lower_left, antiSum_weighted_lower_right,
    antiSum_lowering_coefficients, antiSum_boundary]
  split_ifs <;> simp [antiSum]

end WP.Analysis.DifferentialPolynomials
