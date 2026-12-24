import Papers.WP.Proof.Volumes.BoundaryPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Factorial moments for the original physical boundary length weights. -/

noncomputable section
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP

lemma boundary_weight_cosh (x : ℝ) :
    HasSum (fun k : ℕ => (2 * (k : ℝ) + 1) * boundaryLengthCoefficient x k)
      (Real.cosh (x / 2)) := by
  refine (Real.hasSum_cosh (x / 2)).congr_fun ?_
  intro k
  rw [boundaryLengthCoefficient_eq, show 2 * k + 1 = (2 * k).succ by omega,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity,
    show (((2 * k).factorial : ℕ) : ℝ) ≠ 0 by positivity]

lemma boundary_weight_sinh (x : ℝ) :
    HasSum (fun k : ℕ => (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * boundaryLengthCoefficient x k)
      ((x / 2) * Real.sinh (x / 2)) := by
  let f : ℕ → ℝ := fun k => (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * boundaryLengthCoefficient x k
  have h₀ : f 0 = 0 := by simp [f]
  suffices h : HasSum (fun k : ℕ => f (k + 1)) ((x / 2) * Real.sinh (x / 2)) by
    simpa only [Finset.sum_range_one, h₀, add_zero] using (hasSum_nat_add_iff (f := f) 1).mp h
  refine ((Real.hasSum_sinh (x / 2)).mul_left (x / 2)).congr_fun ?_
  intro k
  have harg : 2 * (k + 1) = (2 * k + 1).succ := by omega
  have harg' : 2 * (k + 1) + 1 = (2 * k + 1).succ.succ := by omega
  change f (k + 1) = (x / 2) * ((x / 2) ^ (2 * k + 1) / (↑(2 * k + 1).factorial : ℝ))
  unfold f
  rw [boundaryLengthCoefficient_eq, harg', Nat.factorial_succ, Nat.factorial_succ, harg]
  push_cast
  rw [Nat.succ_eq_add_one, pow_succ]
  field_simp [show (2 * (k : ℝ) + 2) ≠ 0 by positivity,
    show (2 * (k : ℝ) + 3) ≠ 0 by positivity,
    show (↑(2 * k + 1).factorial : ℝ) ≠ 0 by positivity]
  <;> ring

lemma boundary_weight_first_moment (x : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * boundaryLengthCoefficient x k)
      ((Real.cosh (x / 2) - boundaryFactor 0 x) / 2) := by
  refine (((boundary_weight_cosh x).sub (boundaryLengthCoefficient_hasSum x)).div_const 2).congr_fun ?_
  intro k
  ring

lemma boundary_weight_second_moment (x : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ)^2 * boundaryLengthCoefficient x k)
      (((x / 2) * Real.sinh (x / 2) - Real.cosh (x / 2) + boundaryFactor 0 x) / 4) := by
  refine ((((boundary_weight_sinh x).sub (boundary_weight_cosh x)).add
    (boundaryLengthCoefficient_hasSum x)).div_const 4).congr_fun ?_
  intro k
  ring

lemma boundary_weight_positive_degree (x : ℝ) :
    HasSum (fun k : ℕ => (if 0 < k then 1 else 0) * boundaryLengthCoefficient x k)
      (boundaryFactor 0 x - 1) := by
  let f : ℕ → ℝ := fun k => (if 0 < k then 1 else 0) * boundaryLengthCoefficient x k
  have h₀ : f 0 = 0 := by simp [f]
  suffices h : HasSum (fun k : ℕ => f (k + 1)) (boundaryFactor 0 x - 1) by
    simpa only [Finset.sum_range_one, h₀, add_zero] using (hasSum_nat_add_iff (f := f) 1).mp h
  have hone : boundaryLengthCoefficient x 0 = 1 := by simp [boundaryLengthCoefficient]
  have hsum : HasSum (fun k : ℕ => boundaryLengthCoefficient x (k + 1)) (boundaryFactor 0 x - 1) := by
    apply (hasSum_nat_add_iff (f := boundaryLengthCoefficient x) 1).mpr
    simpa only [Finset.sum_range_one, hone, sub_add_cancel] using boundaryLengthCoefficient_hasSum x
  refine hsum.congr_fun ?_
  intro k
  simp [f]

end WP.V5.Spectral.NonseparatingFirstProof
