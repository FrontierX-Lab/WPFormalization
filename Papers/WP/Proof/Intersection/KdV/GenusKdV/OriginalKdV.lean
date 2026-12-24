import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory
import Papers.WP.Proof.Intersection.KdV.GenusKdV.GenusFirstKdV
import Papers.WP.Proof.Intersection.KdVReduction

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The constructed numerical theory satisfies integrated first KdV for all
genera at least one and all signed labelled tails. -/
theorem firstKdVIdentity_topological (g : ℕ) (hg : 1≤g) (L : List ℤ) :
    WP.FirstKdVIdentity topologicalPsiTheory g L := by
  by_cases hd : L.sum=3*(g:ℤ)-2+L.length
  · have h := tauPsi_first_kdv_of_dimension g hg L hd
    have hdil : tauPsi g (1::0::L) =
        (2*(g:ℝ)+L.length-1)*tauPsi g (0::L) := by
      rw [tauPsi_dilaton g (0::L) (by simp only [WP.Stable,List.length_cons];omega)]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [hdil] at h
    change (2*(g:ℝ)+L.length-1)*tauPsi g (0::L)=
      tauPsi (g-1) (List.replicate 4 0++L)/12+
        (∑ j ∈ Finset.range (g+1), WP.descendantConvolution
          (fun I => tauPsi j (0::0::I)) (fun I => tauPsi (g-j) (0::0::I)) L)/2
    linear_combination h
  · exact WP.firstKdVIdentity_wrong_dimension topologicalPsiTheory g hg L hd

/-- Transfer to an arbitrary original numerical psi theory uses its proved
uniqueness, not an additional KdV or realization premise. -/
theorem firstKdVIdentity_all (P : WP.PsiTheory) (g : ℕ) (hg : 1≤g) (L : List ℤ) :
    WP.FirstKdVIdentity P g L := by
  rw [P.eq_of_unique topologicalPsiTheory]
  exact firstKdVIdentity_topological g hg L

/-- The exact original integrated first KdV statement, strengthened to all
signed tails. No use is made of the deferred theorem in External/KdV. -/
theorem integrated_first_kdv_all_signed (P : WP.PsiTheory) (g : ℕ) (hg : 1≤g)
    (L : List ℤ) :
    (2*(g:ℝ)+(L.length:ℝ)-1)*P.psi g (0::L) =
      P.psi (g-1) (List.replicate 4 0++L)/12+
      (1/2:ℝ)*∑ j ∈ Finset.range (g+1),
        ∑ I ∈ (Finset.range L.length).powerset,
          P.psi j (List.replicate 2 0++WP.selected L I)*
            P.psi (g-j) (List.replicate 2 0++
              WP.selected L ((Finset.range L.length)\I)) := by
  have h := firstKdVIdentity_all P g hg L
  unfold WP.FirstKdVIdentity WP.firstKdVSeparating WP.zeroDescendants
    WP.descendantConvolution at h
  change (2*(g:ℝ)+L.length-1)*P.psi g (0::L)=_ at h
  linear_combination h

/-- Drop-in candidate for the registered INT-KDV root, retaining its exact
original parameters and signed nonnegative-tail hypothesis. -/
theorem integrated_first_kdv_proved (P : WP.PsiTheory) (g : ℕ) (hg : 1≤g)
    (L : List ℤ) (_hL : ∀ a ∈ L, 0≤a) :
    (2*(g:ℝ)+(L.length:ℝ)-1)*P.psi g (0::L) =
      P.psi (g-1) (List.replicate 4 0++L)/12+
      (1/2:ℝ)*∑ j ∈ Finset.range (g+1),
        ∑ I ∈ (Finset.range L.length).powerset,
          P.psi j (List.replicate 2 0++WP.selected L I)*
            P.psi (g-j) (List.replicate 2 0++
              WP.selected L ((Finset.range L.length)\I)) :=
  integrated_first_kdv_all_signed P g hg L

end WP.Analysis.DifferentialPolynomials
