import Papers.WP.Proof.Intersection.KdVReduction
import Papers.WP.Proof.Intersection.GenusZero

/-!
# The complete genus-one first KdV identity

String and dilaton reduce the genus-one equation to the single core tail `[2]`.
That case follows from the genus-one initial value and the proved genus-zero
formula. Thus all marked genus-one cases, including signed degrees and zero
conventions, are proved without the deferred `External.KdV` theorem.
-/

noncomputable section
namespace WP

/-- Every genus-one first KdV identity follows from the two numerical base cases. -/
theorem firstKdVIdentity_genus_one (P : PsiTheory) (L : List ℤ) :
    FirstKdVIdentity P 1 L := by
  apply firstKdVIdentity_of_core P 1 (by omega) _ L
  intro K htwo hdim hlen
  have hlen' : K.length ≤ 1 := by omega
  cases K with
  | nil => norm_num at hdim
  | cons a T =>
    have ht : T = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen'; omega)
    subst T
    have ha : a = 2 := by simpa using hdim
    subst a
    have hzero : P.psi 0 [0, 0, 0, 0, 2] = 1 := by
      have h := pure_genus_zero P [0, 0, 0, 0, 2] (by decide) (by decide)
      norm_num [pure] at h
      exact h
    have hz (g : ℕ) : P.psi g [0, 0] = 0 := by
      apply P.vanish
      right
      right
      norm_num
      omega
    norm_num [FirstKdVIdentity, zeroDescendants, firstKdVSeparating,
      descendantConvolution, selected, Finset.sum_range_succ,
      show ({0} : Finset ℕ).powerset = {∅, {0}} by decide,
      Finset.sum_insert, psi_1_0_2, hzero, hz]

/-- The original integrated-first-KdV expression is proved in every genus-one
marked case. Its statement even permits negative degrees, using the zero convention. -/
theorem integrated_first_kdv_genus_one (P : PsiTheory) (L : List ℤ) :
    (2 * (1 : ℝ) + (L.length : ℝ) - 1) * P.psi 1 (0 :: L) =
      P.psi 0 (List.replicate 4 0 ++ L) / 12 +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range 2,
        ∑ I ∈ (Finset.range L.length).powerset,
          P.psi j (List.replicate 2 0 ++ selected L I) *
            P.psi (1 - j) (List.replicate 2 0 ++ selected L ((Finset.range L.length) \ I)) := by
  simpa [FirstKdVIdentity, zeroDescendants, firstKdVSeparating, descendantConvolution,
    div_eq_mul_inv, mul_comm] using firstKdVIdentity_genus_one P L

end WP
