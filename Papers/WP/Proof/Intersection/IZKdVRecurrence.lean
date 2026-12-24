import Papers.WP.Proof.Intersection.IZStringReduction
import Papers.WP.Proof.Intersection.IZSplitting
import Papers.WP.Proof.External.KdV

/-! The actual degree-two coefficients satisfy the Painlevé recurrence by the
independently registered first integrated KdV identity. -/
noncomputable section
namespace WP

theorem izIntersectionCoefficient_recursion (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    izIntersectionCoefficient P g =
      ((5 * (g : ℝ) - 4) * (5 * (g : ℝ) - 6) / 12) *
        izIntersectionCoefficient P (g - 1) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (g - 1),
        izIntersectionCoefficient P j * izIntersectionCoefficient P (g - j) := by
  have h := External.integrated_first_kdv P g (by omega)
    (List.replicate (3 * g - 2) 2) (by simp)
  have he := congrArg (fun x : ℝ => x / ((3 * g - 2).factorial : ℝ)) h
  simp only [List.length_replicate] at he
  rw [iz_kdv_left P g hg] at he
  rw [add_div, div_right_comm, iz_kdv_nonseparating P g hg] at he
  simp only [mul_div_assoc] at he
  rw [iz_splitting_normalized P g hg] at he
  convert he using 1
  ring

theorem izIntersectionCoefficient_succ (P : PsiTheory) (n : ℕ) (hn : 1 ≤ n) :
    izIntersectionCoefficient P (n + 1) =
      ((25 * (n : ℝ)^2 - 1) / 12) * izIntersectionCoefficient P n +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
        izIntersectionCoefficient P j * izIntersectionCoefficient P (n + 1 - j) := by
  have h := izIntersectionCoefficient_recursion P (n + 1) (by omega)
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show (5 * ((n : ℝ) + 1) - 4) * (5 * ((n : ℝ) + 1) - 6) =
      25 * (n : ℝ)^2 - 1 by ring] using h

end WP
