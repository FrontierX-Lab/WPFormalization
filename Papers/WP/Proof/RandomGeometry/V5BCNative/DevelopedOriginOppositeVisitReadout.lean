import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCornerTags
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas

/-! The original opposite traversal and both exact corner tags are
measurable as finite index readouts on the original code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

open Set MeasureTheory

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates CyclicReroot

private theorem finite_opposite_visits_same_shape (s : Shape) (x y : Coordinates s) :
    contourOppositeVisits (decode s x) = contourOppositeVisits (decode s y) := by
  induction s with
  | nil => rfl
  | node u l r ihl ihr =>
    cases u
    simp only [decode,contourOppositeVisits]
    rw [ihl (leftCoordinates l r x) (leftCoordinates l r y),
      ihr (rightCoordinates l r x) (rightCoordinates l r y)]

/-- Read the indexed original opposite visit. The specified default is
used only outside the actual finite list. -/
def finiteOppositeVisitAt (t : FiniteTree) (i : ℕ) : List Bool × Bool :=
  (finiteContourOppositeVisits t)[i]?.getD ([],true)

theorem measurable_finiteOppositeVisitAt (i : ℕ) :
    Measurable (fun t : FiniteTree => finiteOppositeVisitAt t i) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have h (x : Coordinates s) : finiteOppositeVisitAt ⟨s,x⟩ i = finiteOppositeVisitAt ⟨s,0⟩ i := by
    unfold finiteOppositeVisitAt finiteContourOppositeVisits
    rw [finite_opposite_visits_same_shape s x 0]
  change Measurable (fun x : Coordinates s => finiteOppositeVisitAt ⟨s,x⟩ i)
  simp only [h]
  exact measurable_const

private theorem measurable_origin_contourCornerTag (p : Option (List Bool)) (j : Fin 3) :
    Measurable (fun t : FiniteTree => contourCornerTag (decode t.1 t.2) p j) := by
  cases p with
  | none => exact measurable_const
  | some a =>
    let g (b : Bool) : ContourCornerTag := some (a,if b then some j else none)
    let h (t : FiniteTree) := (trace (.inl t) a).bind (fun q => nodeAngles (.inl t) q.1)
    have hg : Measurable g := measurable_of_finite g
    have hh : Measurable h := (measurable_trace_angles a).comp measurable_inl
    have he : (fun t : FiniteTree => contourCornerTag (decode t.1 t.2) (some a) j) =
        fun t => g (h t).isSome := by
      funext t
      have hA : h t = (treeAfter (decode t.1 t.2) a).bind treeRootAngles := by
        dsimp only [h]
        rw [nodeAngles_projectTraceTree,projectTraceTree_trace]
      rw [hA]
      cases hT : treeAfter (decode t.1 t.2) a with
      | none => simp [contourCornerTag,g,hT]
      | some U => cases U <;> simp [contourCornerTag,g,hT,treeRootAngles]
    rw [he]
    exact hg.comp (measurable_isSome.comp hh)

/-- Original indexed entry tags are Borel in the original finite code. -/
theorem measurable_finiteOppositeVisitStartTag (i : ℕ) :
    Measurable (fun t : FiniteTree => contourVisitStartTag (decode t.1 t.2) (finiteOppositeVisitAt t i)) := by
  have h : Measurable (fun q : FiniteTree × (List Bool × Bool) =>
      contourVisitStartTag (decode q.1.1 q.1.2) q.2) := by
    apply measurable_from_prod_countable_left
    rintro ⟨p,b⟩
    cases b
    · simpa only [contourVisitStartTag,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false] using
        measurable_origin_contourCornerTag (some p) 1
    · simpa only [contourVisitStartTag,Prod.fst,Prod.snd,ite_true] using
        measurable_origin_contourCornerTag (tagParent p) (tagParentSide p+1)
  exact h.comp (measurable_id.prodMk (measurable_finiteOppositeVisitAt i))

/-- Original indexed exit tags are Borel in the original finite code. -/
theorem measurable_finiteOppositeVisitEndTag (i : ℕ) :
    Measurable (fun t : FiniteTree => contourVisitEndTag (decode t.1 t.2) (finiteOppositeVisitAt t i)) := by
  have h : Measurable (fun q : FiniteTree × (List Bool × Bool) =>
      contourVisitEndTag (decode q.1.1 q.1.2) q.2) := by
    apply measurable_from_prod_countable_left
    rintro ⟨p,b⟩
    cases b
    · simpa only [contourVisitEndTag,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false] using
        measurable_origin_contourCornerTag (tagParent p) (tagParentSide p)
    · simpa only [contourVisitEndTag,Prod.fst,Prod.snd,ite_true] using
        measurable_origin_contourCornerTag (some p) 0
  exact h.comp (measurable_id.prodMk (measurable_finiteOppositeVisitAt i))

end WP.V5.Brownian.BC
