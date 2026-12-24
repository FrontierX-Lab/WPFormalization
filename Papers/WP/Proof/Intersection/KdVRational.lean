import Papers.WP.Proof.Intersection.DVVEvaluation
import Papers.WP.Proof.Intersection.KdVReduction

namespace WP

/-- The exact original KdV equation evaluated in the rationals; this is a
computable proposition, not an additional axiom or a modified target. -/
def FirstKdVRational (g : ℕ) (L : List ℤ) : Prop :=
  (2 * (g : ℚ) + L.length - 1) * psiRationalEval g (0 :: L) =
    psiRationalEval (g - 1) (List.replicate 4 0 ++ L) / 12 +
      (1 / 2 : ℚ) * ∑ j ∈ Finset.range (g + 1),
        ∑ I ∈ (Finset.range L.length).powerset,
          psiRationalEval j (List.replicate 2 0 ++ selected L I) *
            psiRationalEval (g - j) (List.replicate 2 0 ++
              selected L ((Finset.range L.length) \ I))

instance (g : ℕ) (L : List ℤ) : Decidable (FirstKdVRational g L) :=
  inferInstanceAs (Decidable (_ = _))

noncomputable section

theorem firstKdVIdentity_iff_rational (P : PsiTheory) (g : ℕ) (L : List ℤ) :
    FirstKdVIdentity P g L ↔ FirstKdVRational g L := by
  simp only [FirstKdVIdentity, firstKdVSeparating, descendantConvolution,
    zeroDescendants, FirstKdVRational]
  simp_rw [← psiRationalEval_correct P]
  norm_cast
  simp [div_eq_mul_inv, mul_comm]

theorem firstKdVIdentity_of_rational (P : PsiTheory) (g : ℕ) (L : List ℤ)
    (h : FirstKdVRational g L) : FirstKdVIdentity P g L :=
  (firstKdVIdentity_iff_rational P g L).mpr h


end
end WP
