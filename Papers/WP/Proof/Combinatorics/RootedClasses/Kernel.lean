import Papers.WP.Proof.Combinatorics.RootedClasses.Bijection
import Papers.WP.Proof.Combinatorics.RootedGenus.Source
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.V5.Stage1.RootedGenus
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)

lemma selected_volume_eq (o : RootedOrbits T S U h (g:=g) (n:=n))
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (T.cut o.val).volumeProduct G x=
      (S.cutData (selectedGenus T S U h o) (selectedCusps T S U h o)).volumeProduct G x :=
  (selectedIsomorphism T S U h o).volumeProduct_eq G x hx (T.cut_stable o.val)

/-- Complete actual original root-anchored classes with every inherited
cusp label included exactly once and the selected histograms prescribed. -/
def rootedClassSet (d : Fin q → ℕ) : Finset (RootedOrbits T S U h (g:=g) (n:=n)) :=
  Finset.univ.filter (fun o => ∀ i∈U, cutCuspHistogram (selectedCusps T S U h o) i=d i)

/-- The class filter means existence of an ACTUAL realization satisfying
the original selected genera and histograms; the equivalence removes the
chosen-realization convention under the exact SOURCE threshold. -/
theorem rootedClassSet_mem_iff_realization (hS : S.Connected) (hU : U.Nonempty)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (d : Fin q → ℕ) (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    o∈rootedClassSet T S U h d ↔
      ∃ R : S.Realization (T.cut o.val),
        (∀ i∈U, R.genus i=h i) ∧ (∀ i∈U, cutCuspHistogram R.cusps i=d i) := by
  constructor
  · intro ho
    exact ⟨selectedRealization T S U h o,selectedRealization_roots T S U h o,(Finset.mem_filter.mp ho).2⟩
  · rintro ⟨R,hr,hd⟩
    have he := (selected_assignments_eq_of_realization T S hS U hU h hlarge o R hr).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [he]
    exact hd

/-- Exact SAME-G original class sum across ALL exterior genera and cusp
labels, not a restricted preferred realization class family. The complete
bijection and volume transport are proved; no class-count premise is used. -/
theorem actual_rooted_class_sum_eq_joint (hS : S.Connected) (hU : U.Nonempty)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (d : Fin q → ℕ) (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈rootedClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)=
      jointKernel P G S U h d g n x := by
  let e := completeAssignmentEquiv T S hS U hU h hlarge (n:=n)
  let fraw : ((Fin q → ℕ)×(Fin n → Fin q)) → ℝ := fun z =>
    if (∀ i∈U, cutCuspHistogram z.2 i=d i) then (S.cutData z.1 z.2).volumeProduct G x else 0
  let f : completeAssignments S U h (g:=g) (n:=n) → ℝ := fun z => fraw z.val
  rw [rootedClassSet,Finset.sum_filter]
  calc
    _ = ∑ o : RootedOrbits T S U h (g:=g) (n:=n), f (e o) := by
      apply Finset.sum_congr rfl
      intro o _
      change (if (∀ i∈U, cutCuspHistogram (selectedCusps T S U h o) i=d i) then (T.cut o.val).volumeProduct G x else 0)=
        (if (∀ i∈U, cutCuspHistogram (selectedCusps T S U h o) i=d i) then
          (S.cutData (selectedGenus T S U h o) (selectedCusps T S U h o)).volumeProduct G x else 0)
      split_ifs
      · exact selected_volume_eq T S U h o x hx
      · rfl
    _ = ∑ z : completeAssignments S U h (g:=g) (n:=n), f z := Equiv.sum_comp e f
    _ = ∑ z∈completeAssignments S U h (g:=g) (n:=n), fraw z := by
      change (∑ z : completeAssignments S U h (g:=g) (n:=n), fraw z.val)=_
      exact Finset.sum_coe_sort _ fraw
    _ = jointKernel P G S U h d g n x := by
      rw [completeAssignments,Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
      unfold jointKernel rootCuspKernel
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro sigma _
      by_cases hs : ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)
      · by_cases hr : ∀ i∈U, cutCuspHistogram sigma i=d i <;> simp [fraw,hs,hr]
      · simp [hs]

end WP.V5.Stage1.RootedClasses
