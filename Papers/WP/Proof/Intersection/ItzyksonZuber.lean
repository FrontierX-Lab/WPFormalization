import Papers.WP.Proof.Intersection.IZKdVRecurrence
import Papers.WP.Proof.Analysis.IZCanonicalRecurrence

/-! Identification of the actual degree-two intersection numbers with the
fixed rational Painlevé coefficients. The sole deferred classical dependency
is the original first KdV theorem; no Itzykson–Zuber assumption is used. -/
noncomputable section
namespace WP

/-- The actual intersection coefficients equal the canonical Painlevé
rescaling for every positive genus. -/
theorem izIntersectionCoefficient_eq_zeroInstanton (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    izIntersectionCoefficient P g =
      -(4 : ℝ)^g * (HigherOrder.zeroInstantonCoefficient g : ℝ) := by
  exact Analysis.iz_recurrence_eq_zeroInstantonCoefficient
    (izIntersectionCoefficient P) (izIntersectionCoefficient_one P)
    (izIntersectionCoefficient_succ P) g hg

/-- The exact original Itzykson–Zuber formula, with its original factorial,
powers of two and the two distinct linear denominator factors. -/
theorem itzykson_zuber_from_kdv (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    pure P g (List.replicate (3 * g - 3) 2) =
      (2 : ℝ)^g * ((3 * g - 3).factorial : ℝ) *
        (-(2 : ℝ)^g * (HigherOrder.zeroInstantonCoefficient g : ℝ)) /
          (((5 * g - 5 : ℕ) : ℝ) * ((5 * g - 3 : ℕ) : ℝ)) := by
  have h := izIntersectionCoefficient_eq_pure P g hg
  have hd1 : ((5 * g - 5 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 5 * g - 5 ≠ 0 by omega)
  have hd2 : ((5 * g - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 5 * g - 3 ≠ 0 by omega)
  have hf : ((3 * g - 3).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * g - 3)
  calc
    _ = ((3 * g - 3).factorial : ℝ) * izIntersectionCoefficient P g /
        (((5 * g - 5 : ℕ) : ℝ) * ((5 * g - 3 : ℕ) : ℝ)) := by
      rw [h]
      field_simp
    _ = _ := by
      rw [izIntersectionCoefficient_eq_zeroInstanton P g (by omega),
        show (4 : ℝ)^g = (2 : ℝ)^g * (2 : ℝ)^g by rw [← mul_pow]; norm_num]
      ring

end WP
