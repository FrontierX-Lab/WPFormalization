import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedContourClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOriginalVisitWindows

/-! The original right-first visits form one metric walk with the same
actual clipped point at every occurrence of an original vertex. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet

private theorem contourCornerTag_address (T : AngleTree) (a : Option (List Bool)) (j : Fin 3) :
    (contourCornerTag T a j).map Prod.fst = a := by
  cases a <;> rfl

private theorem finiteOriginIndexedVisitEndTag_eq_next (t : StrictFiniteTree 0) {i : ℕ}
    (hi : i < (finiteContourOppositeVisits t.val).length) :
    let T := decode t.val.1 t.val.2
    contourVisitStartTag T (finiteOppositeVisitAt t.val (i+1)) =
      contourVisitEndTag T (finiteOppositeVisitAt t.val i) := by
  classical
  intro T
  let a := contourVisitEndTag T (finiteOppositeVisitAt t.val i)
  let g : StrictFiniteTree 0 → ContourCornerTag → ℝ := fun _ b => if b = a then 0 else 1
  have h := finiteOriginIndexedVisitPhase_next g t hi
  change g t (contourVisitStartTag T (finiteOppositeVisitAt t.val (i+1))) = g t a at h
  by_contra he
  change contourVisitStartTag T (finiteOppositeVisitAt t.val (i+1)) ≠ a at he
  simp only [g,ite_eq_right he,ite_eq_left rfl,one_ne_zero] at h

/-- The vertex pointed to by an indexed original contour mark. The old
root is used beyond the contour, and every genuine index has its
validated original vertex address. -/
def finiteOriginIndexedSpineVertex (t : StrictFiniteTree 0) (i : ℕ) : Vertex (.inl t.val) := by
  classical
  let T := decode t.val.1 t.val.2
  let a := (contourVisitStartTag T (finiteOppositeVisitAt t.val i)).map Prod.fst
  exact if h : match a with | none => True | some p => ValidAddress (.inl t.val) p
    then ⟨a,h⟩ else rootVertex (.inl t.val)

/-- The common start and successor indices read the same original vertex
addresses as both directions of every actual marked visit. -/
theorem finiteOriginIndexedSpineVertex_at_visit (t : StrictFiniteTree 0) {i : ℕ}
    (hi : i < (finiteContourOppositeVisits t.val).length)
    (v w : Vertex (.inl t.val))
    (hv : v.val = tagParent (finiteOppositeVisitAt t.val i).1)
    (hw : w.val = some (finiteOppositeVisitAt t.val i).1) :
    let d := (finiteOppositeVisitAt t.val i).2
    finiteOriginIndexedSpineVertex t i = (if d then v else w) ∧
      finiteOriginIndexedSpineVertex t (i+1) = (if d then w else v) := by
  intro d
  let q := finiteOppositeVisitAt t.val i
  let T := decode t.val.1 t.val.2
  have hEnd := finiteOriginIndexedVisitEndTag_eq_next t hi
  change contourVisitStartTag T (finiteOppositeVisitAt t.val (i+1)) = contourVisitEndTag T q at hEnd
  have hRead (p : Vertex (.inl t.val)) (n : ℕ)
      (h : (contourVisitStartTag T (finiteOppositeVisitAt t.val n)).map Prod.fst = p.val) :
      finiteOriginIndexedSpineVertex t n = p := by
    have hv' : match (contourVisitStartTag T (finiteOppositeVisitAt t.val n)).map Prod.fst with
        | none => True | some p => ValidAddress (.inl t.val) p :=
      h.symm ▸ p.property
    apply Subtype.ext
    dsimp only [finiteOriginIndexedSpineVertex]
    rw [dite_eq_left hv']
    exact h
  refine ⟨hRead _ i ?_,hRead _ (i+1) ?_⟩
  · change (contourVisitStartTag T q).map Prod.fst = (if q.2 then v else w).val
    cases hd : q.2 <;>
      simp [contourVisitStartTag,hd,contourCornerTag_address,hv,hw,q]
  · rw [hEnd]
    change (contourVisitEndTag T q).map Prod.fst = (if q.2 then w else v).val
    cases hd : q.2 <;>
      simp [contourVisitEndTag,hd,contourCornerTag_address,hv,hw,q]

/-- Distances along any original ordered block of contour visits are
bounded by the exact number of its steps times the clipped edge bound.
Both endpoints and every intermediate common vertex are on the same
physical developed atlas, so repeated visits have the same point. -/
theorem finiteOriginIndexedSpine_dist_le_contour_steps
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ × ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ (finiteContourOppositeVisits t.val).length) :
    let point (k : ℕ) := finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t k)
    dist (point i) (point j) ≤ ((j-i:ℕ):ℝ)*(2*Real.log (Real.pi/ε)) := by
  intro point
  let D := (finiteContourOppositeVisits t.val).length
  have hStep (k : ℕ) (hk : k < D) : dist (point k) (point (k+1)) ≤ 2*Real.log (Real.pi/ε) := by
    let q := finiteOppositeVisitAt t.val k
    obtain ⟨v,w,hV,hW,hSide⟩ := finiteOrigin_actual_contour_address_side_pair t q.1
      (finiteContourOppositeVisits_valid_address t.val q (finiteOppositeVisitAt_mem hk))
    obtain ⟨hStart,hEnd⟩ := finiteOriginIndexedSpineVertex_at_visit t hk v w hV hW
    have hBound := actual_adjacent_clipped_spine_points_dist_lt_log t (F.realize t) hN v w
      (tagParentSide q.1) 0 hSide ε hε hAngles
    change dist (finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t k))
      (finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t (k+1))) ≤ _
    rw [hStart,hEnd]
    change dist (finiteOriginClippedSpinePoint t (F.realize t) (if q.2 then v else w))
      (finiteOriginClippedSpinePoint t (F.realize t) (if q.2 then w else v)) ≤ _
    cases hd : q.2
    · simpa only [hd,Bool.false_eq_true,ite_false,dist_comm] using hBound.le
    · simpa only [hd,ite_true] using hBound.le
  have hTerm (k : ℕ) (hk : k < j-i) : dist (point (i+k)) (point (i+(k+1))) ≤
      2*Real.log (Real.pi/ε) := by
    rw [←Nat.add_assoc]
    exact hStep (i+k) (by dsimp only [D]; omega)
  have hSum := dist_le_range_sum_of_dist_le (f := fun k => point (i+k))
    (d := fun _ => 2*Real.log (Real.pi/ε)) (j-i) (fun {k} hk => hTerm k hk)
  simpa only [Nat.add_zero,Nat.add_sub_of_le hij,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    using hSum

end WP.V5.Brownian.BC
