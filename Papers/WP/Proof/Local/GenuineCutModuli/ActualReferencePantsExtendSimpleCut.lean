import Papers.WP.Proof.Local.GenuineCutModuli.FullRankNativeCutTrivalence
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedMulticurveRefinement
import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCurveCrossings
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RebasedNativeCuffReference
import Mathlib.Logic.Equiv.Fintype

/-! A genuine finite simple original partial cut extends to a full
reference pants system with its given labelled based axes unchanged. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.DisjointCarriers WP.V5.BoundaryRelabelProposal
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicCusps

set_option maxHeartbeats 1700000 in
-- Transfer the actual bounded native refinement and the literal based partial axes.
/-- Every genuine finite simple cut on the original surface is contained
in full reference pants using the original labels and original lifts at
any specified distinct full-cut indices. -/
theorem exists_actual_reference_pants_extending_simple_cut
    (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {n g k : ℕ} (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
    (a : Fin k → PSLAxis R.val) (ha : IsSimpleCut R.val a)
    (ι : Fin k ↪ Fin (pantsDimension g n)) :
    ∃ E : ReferencePants R P g, (∀ i, E.axis (ι i) = a i) ∧
      ∀ i, (actualReferencePantsCut R l P E).classes (ι i) = prescribedNativeTuple R.val l a i := by
  classical
  by_cases hk : k = 0
  · subst k
    exact ⟨D, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let Δ := l.group
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let Q := liftHomeomorph R.val l
  let m := pantsDimension g n
  let κ := prescribedNativeTuple R.val l a
  let hκ := prescribedNativeTuple_simple_disjoint R.val l a ha
  let K := orderedCut Δ κ
  let o := orderedCutEquiv Δ κ hκ.1
  have hK : K.Nonempty := ⟨o ⟨0, Nat.pos_of_ne_zero hk⟩, (o ⟨0, Nat.pos_of_ne_zero hk⟩).property⟩
  have hCard : K.card = k := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr o).symm
  have hGenus := actual_reference_geometricGenus R l hf P D
  have hDim : K.card ≤ pantsDimension (completeBorderedGeometry Δ hf).genus n := by
    rw [hCard, completeBorderedGeometry_genus, hGenus]
    exact actual_original_simple_cut_rank_le_pants_dimension l D a ha
  have hB : BddAbove (Classes.length Δ '' (↑K : Set (Classes.Primitive Δ))) :=
    (K.finite_toSet.image _).bddAbove
  obtain ⟨B,hB⟩ := hB
  obtain ⟨F,hKF,hF,hSimple,hDisj,_⟩ := exists_actual_bounded_pants_refinement
    Δ hf β K hK (orderedCut_simple Δ κ hκ.2.1) (orderedCut_disjoint Δ κ hκ.2.2) B
      (fun c hc => hB (mem_image_of_mem _ hc)) hDim
  have hFm : F.card = m := by
    rw [completeBorderedGeometry_genus, hGenus] at hF
    exact hF
  let f : Fin m ≃ (↑F : Type) :=
    (finCongr ((Fintype.card_coe F).trans hFm).symm).trans (Fintype.equivFin (↑F : Type)).symm
  let j : (↑K : Type) ↪ (↑F : Type) :=
    ⟨fun c => ⟨c.val, hKF c.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : (↑F : Type) => v.val) h)⟩
  let natural : Fin k ↪ Fin m := (o.toEmbedding.trans j).trans f.symm.toEmbedding
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair natural ι natural.injective ι.injective
  let σ := τ.symm.trans f
  have hσ (i : Fin k) : (σ (ι i)).val = κ i := by
    rw [← hτ i]
    change (f (τ.symm (τ (f.symm (j (o i)))))).val = κ i
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  let b (j : Fin m) : PSLAxis R.val := if hj : j ∈ range ι then a (Classical.choose hj)
    else nativeShiftedPhysicalWaist R l (σ j).val 1
  have hAt (i : Fin k) : b (ι i) = a i := by
    simp only [b, dite_eq_left (mem_range_self i)]
    exact congrArg a (ι.injective (Classical.choose_spec (mem_range_self i)))
  have hTrace (j : Fin m) : Q '' Classes.trace Δ (σ j).val = curveTrace (b j) := by
    by_cases hj : j ∈ range ι
    · obtain ⟨i, rfl⟩ := hj
      rw [hAt, hσ]
      exact prescribedNativeTuple_trace R.val l a i
    · simp only [b, dite_eq_right hj]
      exact (nativeShiftedPhysicalWaist_trace_simple R l (σ j).val 1
        (hSimple (σ j).val (σ j).property)).1
  have hbSimple (j : Fin m) :
      InjOn (projection R.val ∘ (b j).axis) (Ico 0 (b j).period) := by
    by_cases hj : j ∈ range ι
    · obtain ⟨i, rfl⟩ := hj
      rw [hAt]
      exact ha.1 i
    · simp only [b, dite_eq_right hj]
      exact (nativeShiftedPhysicalWaist_trace_simple R l (σ j).val 1
        (hSimple (σ j).val (σ j).property)).2
  have hbDisj (i j : Fin m) (hij : i ≠ j) : Disjoint (curveTrace (b i)) (curveTrace (b j)) := by
    rw [← hTrace i, ← hTrace j]
    have hNe : (σ i).val ≠ (σ j).val := fun h => hij (σ.injective (Subtype.ext h))
    exact (hDisj (σ i).val (σ i).property (σ j).val (σ j).property hNe).image Q.injective.injOn
      subset_union_left subset_union_right
  let hCut : IsSimpleCut R.val b := ⟨hbSimple, hbDisj⟩
  let κ' := prescribedNativeTuple R.val l b
  let hκ' := prescribedNativeTuple_simple_disjoint R.val l b hCut
  have hPants := actual_full_rank_native_cut_trivalent
    Δ κ' hκ'.1 hκ'.2.1 hκ'.2.2 hf β hGenus D.stable rfl
  obtain ⟨E,hE⟩ := exists_original_reference_pants_of_trivalent_cut R l P hf b hCut D hPants
  have hTuple := original_reference_pants_native_tuple_of_trace l E (fun j => (σ j).val)
    (fun j => by rw [hE]; exact hTrace j)
  refine ⟨E, fun i => (congrFun hE (ι i)).trans (hAt i), fun i => ?_⟩
  exact (congrFun hTuple (ι i)).trans (hσ i)

end WP.V5.GenuineChildCut
