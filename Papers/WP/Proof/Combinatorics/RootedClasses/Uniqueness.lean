import Papers.WP.Proof.Combinatorics.RootedClasses.Classes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.V5.Stage1.RootedGenus

/-- At the exact SOURCE threshold, ALL realizations of the SAME original
cut satisfying its selected-root genera have the same complete original
genus and cusp assignments. This removes arbitrary choice explicitly. -/
theorem realization_assignments_unique {r q n g : ℕ} (S : CutSkeleton r q)
    (hS : S.Connected) (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    {D : MulticurveCutData n r} (R Q : S.Realization D)
    (hR : ∀ i∈U, R.genus i=h i) (hQ : ∀ i∈U, Q.genus i=h i)
    (hEuler : (∑ i, Q.genus i)+r+1=g+q)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g) :
    R.genus=Q.genus ∧ R.cusps=Q.cusps := by
  have I := R.isomorphism.symm.trans Q.isomorphism
  exact source_root_assignments_eq S hS U hU h R.genus Q.genus hR hQ hEuler hlarge R.cusps Q.cusps I

/-- In particular the actual selected class allocation recovers ANY real
root-anchored realization, not only a preferred convention. -/
theorem selected_assignments_eq_of_realization
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (o : RootedOrbits T S U h (g:=g) (n:=n))
    (R : S.Realization (T.cut o.val)) (hR : ∀ i∈U, R.genus i=h i) :
    selectedGenus T S U h o=R.genus ∧ selectedCusps T S U h o=R.cusps :=
  realization_assignments_unique S hS U hU h (selectedRealization T S U h o) R
    (selectedRealization_roots T S U h o) hR (realization_euler T S o.val R) hlarge

end WP.V5.Stage1.RootedClasses
