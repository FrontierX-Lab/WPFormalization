import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeparatingTwoGapSurgery
import Papers.WP.Proof.Geometry.ActualSeparatingCuffNoSingleCross
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricPantsPaths
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameOmittedComplexityOne
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferencePantsExtendSimpleCut

/-! The quantitative original complexity-one surgeries are actual
reference-pants moves with the same spectator geodesics. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.Statements
open WP.V5.Local.MarkedReference
open WP.V5.GenuineChildCut WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "m" => pantsDimension g n
local notation "π₀" => projection R.val
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l

/-- The literal marked original cuff, viewed as a simple original curve. -/
def originalReferenceCuffCurve (D : ReferencePants R P g) (i : Fin m) :
    ActualSimpleOriginalCurve R.val := ⟨D.axis i,D.simple i⟩

include l in
/-- An arbitrary original replacement disjoint from the spectators
extends to a full actual reference keeping every spectator exactly. -/
theorem exists_actual_reference_replacing_cuff_retaining_all_others
    (D : ReferencePants R P g) (i : Fin m) (w : ActualSimpleOriginalCurve R.val)
    (hw : ∀ j, j ≠ i → Disjoint (curveTrace w.val) (curveTrace (D.axis j))) :
    ∃ E : ReferencePants R P g, E.axis i = w.val ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  classical
  let a (j : Fin m) := if j = i then w.val else D.axis j
  have ha : IsSimpleCut R.val a := by
    constructor
    · intro j
      change InjOn (π₀ ∘ (a j).axis) (Ico 0 (a j).period)
      by_cases hj : j = i
      · simpa only [a,hj,ite_true] using w.property
      · rw [show a j = D.axis j by simp [a,hj]]
        intro s hs t ht he
        exact D.simple j hs ht he
    · intro j k hjk
      change Disjoint (curveTrace (a j)) (curveTrace (a k))
      by_cases hj : j = i
      · have hk : k ≠ i := fun he => hjk (hj.trans he.symm)
        simpa only [a,hj,hk,ite_true,ite_false] using hw k hk
      · by_cases hk : k = i
        · simpa only [a,hj,hk,ite_true,ite_false] using (hw j hj).symm
        · simpa only [a,hj,hk,ite_false] using D.disjoint j k hjk
  obtain ⟨E,hE,_⟩ := exists_actual_reference_pants_extending_simple_cut R l P D a ha
    (Function.Embedding.refl (Fin m))
  have hAt (j : Fin m) : E.axis j = a j := hE j
  refine ⟨E,?_,?_⟩
  · simpa [a] using hAt i
  · intro j hj
    simpa [a,hj] using hAt j

set_option maxHeartbeats 1250000 in
-- The original omitted chamber is the same physical cofinite component on both sides.
/-- Two genuine full reference pants that retain all spectators and
have intersecting replaced cuffs give the same loop type at that cuff. -/
theorem actual_reference_intersecting_swap_nonloop_iff
    (D E : ReferencePants R P g) (i : Fin m)
    (hRetain : ∀ j, j ≠ i → E.axis j = D.axis j)
    (hPhysical : (curveTrace (E.axis i) ∩ curveTrace (D.axis i)).Nonempty) :
    OriginalNativeCuffNonloop l D i ↔ OriginalNativeCuffNonloop l E i := by
  classical
  let ae := actualReferencePantsCut R l P D
  let be := actualReferencePantsCut R l P E
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let U := {j : Fin m // j ≠ i}
  let ι : Fin (Fintype.card U) ↪ Fin m :=
    (Fintype.equivFin U).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hOmit (j : Fin m) : j ∉ range ι ↔ j = i := by
    constructor
    · intro hj
      by_contra hj'
      exact hj ⟨Fintype.equivFin U ⟨j,hj'⟩,by
        change ((Fintype.equivFin U).symm (Fintype.equivFin U ⟨j,hj'⟩)).val = j
        rw [Equiv.symm_apply_apply]⟩
    · rintro rfl ⟨u,hu⟩
      exact ((Fintype.equivFin U).symm u).property hu
  have hOldTrace (j : Fin m) : e '' Classes.trace Δ (ae.classes j) = curveTrace (D.axis j) := by
    rw [ae.class_eq j,Classes.trace_classOf,image_image]
    rfl
  have hNewTrace (j : Fin m) : e '' Classes.trace Δ (be.classes j) = curveTrace (E.axis j) := by
    rw [be.class_eq j,Classes.trace_classOf,image_image]
    rfl
  have hKeep : be.classes ∘ ι = ae.classes ∘ ι := by
    funext j
    apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective Δ
    apply (e).injective.image_injective
    change e '' Classes.trace Δ (be.classes (ι j)) = e '' Classes.trace Δ (ae.classes (ι j))
    rw [hNewTrace,hOldTrace]
    exact congrArg curveTrace (hRetain (ι j) ((Fintype.equivFin U).symm j).property)
  have hMeet : (Classes.trace Δ (be.classes i) ∩ Classes.trace Δ (ae.classes i)).Nonempty := by
    obtain ⟨p,h⟩ := hPhysical
    rw [← hNewTrace,← hOldTrace] at h
    obtain ⟨⟨x,hx,he⟩,⟨y,hy,he'⟩⟩ := h
    exact ⟨x,hx,((e).injective (he.trans he'.symm)).symm ▸ hy⟩
  have hFine := actual_pants_cut_boundaryCount_eq_three Δ ae.classes ae.injective ae.simple
    ae.disjoint hf β D.stable rfl ae.component_count ae.component_topology
  have hFine' := actual_pants_cut_boundaryCount_eq_three Δ be.classes be.injective be.simple
    be.disjoint hf β E.stable rfl be.component_count be.component_topology
  have hSame := actual_intersecting_replacement_nonloop_iff Δ ae.classes be.classes
    ae.injective be.injective ae.simple be.simple ae.disjoint be.disjoint hf β ι
    i hOmit hKeep hMeet (fun j => ⟨(hFine j).2,(hFine j).1⟩)
    (fun j => ⟨(hFine' j).2,(hFine' j).1⟩)
  exact hSame

set_option maxHeartbeats 1250000 in
-- Both exact original finite-cut objects and omitted chamber labels enter the move.
/-- Exactly two actual hits on the old separating cuff produce the
literal original four-ended move and identify the new nonloop cuff. -/
theorem exists_actual_two_hit_reference_four_ended_move
    (D : ReferencePants R P g) (i : Fin m) (hNonloop : OriginalNativeCuffNonloop l D i)
    (w : ActualSimpleOriginalCurve R.val)
    (hw : ∀ j, j ≠ i → Disjoint (curveTrace w.val) (curveTrace (D.axis j)))
    (hTwo : actualCurveTraceIntersectionCount w (originalReferenceCuffCurve D i) = 2) :
    ∃ E : ReferencePants R P g, OriginalGeometricPantsMove l D E ∧
      OriginalNativeCuffNonloop l E i ∧ E.axis i = w.val ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  classical
  let old := originalReferenceCuffCurve D i
  change actualCurveTraceIntersectionCount w old = 2 at hTwo
  have hDiff : curveTrace w.val ≠ curveTrace (D.axis i) := by
    intro h
    change curveTrace w.val = curveTrace old.val at h
    simp [actualCurveTraceIntersectionCount,h] at hTwo
  have hPairCard : (curveTrace w.val ∩ curveTrace (D.axis i)).ncard = 2 := by
    have he : curveTrace w.val ≠ curveTrace old.val := hDiff
    change Nat.card ↥(curveTrace w.val ∩ curveTrace old.val) = 2
    simpa only [actualCurveTraceIntersectionCount,he,ite_false] using hTwo
  obtain ⟨p,q,hpq,hPair⟩ := Set.ncard_eq_two.mp hPairCard
  obtain ⟨E,hEi,hRetain⟩ := exists_actual_reference_replacing_cuff_retaining_all_others l D i w hw
  have hPhysical : (curveTrace (E.axis i) ∩ curveTrace (D.axis i)).Nonempty := by
    rw [hEi,hPair]
    exact ⟨p,mem_insert _ _⟩
  have hSame := actual_reference_intersecting_swap_nonloop_iff l D E i hRetain hPhysical
  have hNonloop' : OriginalNativeCuffNonloop l E i := hSame.mp hNonloop
  have hStep : OriginalGeometricPantsMove l D E :=
    .fourEnded i (fun j => (congrArg curveTrace (hRetain j.val j.property)).symm)
      (by rwa [hEi]) p q hpq (by rwa [hEi]) hNonloop hNonloop'
  exact ⟨E,hStep,hNonloop',hEi,hRetain⟩


/-- Exactly one actual projected hit gives a literal S move, retaining
the old loop type and all original spectator axes. -/
theorem exists_actual_one_hit_reference_torus_move
    (D : ReferencePants R P g) (i : Fin m) (hLoop : ¬ OriginalNativeCuffNonloop l D i)
    (w : ActualSimpleOriginalCurve R.val)
    (hw : ∀ j, j ≠ i → Disjoint (curveTrace w.val) (curveTrace (D.axis j)))
    (hOne : actualCurveTraceIntersectionCount w (originalReferenceCuffCurve D i) = 1) :
    ∃ E : ReferencePants R P g, OriginalGeometricPantsMove l D E ∧
      ¬ OriginalNativeCuffNonloop l E i ∧ E.axis i = w.val ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  classical
  let old := originalReferenceCuffCurve D i
  change actualCurveTraceIntersectionCount w old = 1 at hOne
  have hDiff : curveTrace w.val ≠ curveTrace old.val := by
    intro h
    simp [actualCurveTraceIntersectionCount,h] at hOne
  have hCard : (curveTrace w.val ∩ curveTrace (D.axis i)).ncard = 1 := by
    change Nat.card ↥(curveTrace w.val ∩ curveTrace old.val) = 1
    simpa only [actualCurveTraceIntersectionCount,hDiff,ite_false] using hOne
  obtain ⟨p,hSingleton⟩ := Set.ncard_eq_one.mp hCard
  obtain ⟨E,hEi,hRetain⟩ := exists_actual_reference_replacing_cuff_retaining_all_others l D i w hw
  have hPhysical : (curveTrace (E.axis i) ∩ curveTrace (D.axis i)).Nonempty := by
    rw [hEi,hSingleton]
    exact ⟨p,mem_singleton _⟩
  have hBoth : (curveTrace (D.axis i) ∩ curveTrace (E.axis i)).Subsingleton := by
    rw [inter_comm,hEi,hSingleton]
    exact Set.subsingleton_singleton
  have hSame := actual_reference_intersecting_swap_nonloop_iff l D E i hRetain hPhysical
  have hLoop' : ¬ OriginalNativeCuffNonloop l E i := fun h => hLoop (hSame.mpr h)
  have hStep : OriginalGeometricPantsMove l D E :=
    .torus i (fun j => (congrArg curveTrace (hRetain j.val j.property)).symm)
      (by rwa [inter_comm]) hBoth
  exact ⟨E,hStep,hLoop',hEi,hRetain⟩

end WP.V5.BoundaryRelabelProposal
