import Papers.WP.Proof.Combinatorics.RootedClasses.Uniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.AnchoredLeading
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
  (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
  (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)

include hU hlarge in
/-- Every stable full original genus/cusp assignment is realized by an
actual multicurve class; SOURCE rigidity recovers its EXACT labels. -/
theorem selectedAssignment_surjective :
    Function.Surjective (selectedAssignment T S U h hS (g:=g) (n:=n)) := by
  intro z
  have hm := (Finset.mem_filter.mp z.property)
  have ha := (Finset.mem_product.mp hm.1).1
  have hs := hm.2
  have hspec := (completeGenusFamily_exact S hS U h g z.val.1).mp ha
  have hc : (S.cutData z.val.1 z.val.2).ConnectedWithin Finset.univ := hS
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes (g:=g) (S.cutData z.val.1 z.val.2) hs hc hspec.2
  let R : S.Realization (T.cut o) := realizationOfIsomorphism S z.val.1 z.val.2 I.symm
  have hgen : R.genus=z.val.1 := realizationOfIsomorphism_genus S z.val.1 z.val.2 I.symm
  have hcusp : R.cusps=z.val.2 := realizationOfIsomorphism_cusps S z.val.1 z.val.2 I.symm
  have hr : ∀ i∈U, R.genus i=h i := by rw [hgen];exact hspec.1
  let O : RootedOrbits T S U h (g:=g) (n:=n) := ⟨o,⟨R,hr⟩⟩
  have hrec := selected_assignments_eq_of_realization T S hS U hU h hlarge O R hr
  refine ⟨O,Subtype.ext ?_⟩
  change (selectedGenus T S U h O,selectedCusps T S U h O)=z.val
  exact Prod.ext (hrec.1.trans hgen) (hrec.2.trans hcusp)

/-- TRUE original multicurve classes with fixed selected-root genera
biject with ALL stable original genus/cusp assignments, under the original
large-genus range. No class bijection or count is an input. -/
def completeAssignmentEquiv :
    RootedOrbits T S U h (g:=g) (n:=n) ≃ completeAssignments S U h (g:=g) (n:=n) :=
  Equiv.ofBijective (selectedAssignment T S U h hS)
    ⟨selectedAssignment_injective T S U h hS,selectedAssignment_surjective T S hS U hU h hlarge⟩

end WP.V5.Stage1.RootedClasses
