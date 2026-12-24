import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSingleContourPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedTurnCompatibility

/-! Successive full visits meet in the identical finite frame at an
original cubic vertex, with the correct local ordered companion sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

namespace FiniteOriginIndexedRedVisit

variable {t : StrictFiniteTree 0} {R : FiniteRealization t.val}
variable {q : List Bool × Bool} {l u : ℝ}

def startVertex (A : FiniteOriginIndexedRedVisit t R q l u) : Vertex (.inl t.val) :=
  if q.2 then A.parent else A.child

def endVertex (A : FiniteOriginIndexedRedVisit t R q l u) : Vertex (.inl t.val) :=
  if q.2 then A.child else A.parent

def startCorner (_A : FiniteOriginIndexedRedVisit t R q l u) : Fin 3 :=
  if q.2 then tagParentSide q.1+1 else 1

def endCorner (_A : FiniteOriginIndexedRedVisit t R q l u) : Fin 3 :=
  if q.2 then 0 else tagParentSide q.1

theorem startTag (A : FiniteOriginIndexedRedVisit t R q l u) :
    finiteOriginRedVertexCornerTag t A.startVertex A.startCorner =
      contourVisitStartTag (decode t.val.1 t.val.2) q := by
  rw [finiteOrigin_actual_vertex_cornerTag_eq_contour]
  cases h : q.2 <;> simp [startVertex,startCorner,contourVisitStartTag,h,A.parent_eq,A.child_eq]

theorem endTag (A : FiniteOriginIndexedRedVisit t R q l u) :
    finiteOriginRedVertexCornerTag t A.endVertex A.endCorner =
      contourVisitEndTag (decode t.val.1 t.val.2) q := by
  rw [finiteOrigin_actual_vertex_cornerTag_eq_contour]
  cases h : q.2 <;> simp [endVertex,endCorner,contourVisitEndTag,h,A.parent_eq,A.child_eq]

private def cornerInRoot (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) (j : Fin 3) (δ : R.cusps.lift.group) : Prop :=
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ))))
    (finiteOriginKleinTileCorner t R (v,1) j) = Complex.I

theorem startMarks (A : FiniteOriginIndexedRedVisit t R q l u) :
    cornerInRoot t R A.startVertex A.startCorner A.deck ∧
      cornerInRoot t R A.startVertex (A.startCorner+2) A.companionDeck := by
  let j := tagParentSide q.1
  have hA := A.mark
  have hB := A.companionMark
  by_cases h : q.2 = true
  · simp only [h,ite_true] at hA hB
    simp only [cornerInRoot,startVertex,startCorner,h,ite_true,add_assoc,
      show (1+2:Fin 3) = 0 by decide,add_zero]
    exact ⟨hA,hB⟩
  · have h₀ := finiteOrigin_directed_visit_seam_corner_eq t R A.parent A.child j 0 A.adjacent 1 false
    have h₁ := finiteOrigin_directed_visit_seam_corner_eq t R A.parent A.child j 0 A.adjacent 1 true
    simp only [j,Bool.false_eq_true,ite_false,ite_true,zero_add] at h₀ h₁
    simp [h,h₀,h₁] at hA hB
    simp [cornerInRoot,startVertex,startCorner,h,show (1+2:Fin 3) = 0 by decide]
    exact ⟨hA,hB⟩

theorem endMarks (A : FiniteOriginIndexedRedVisit t R q l u) :
    cornerInRoot t R A.endVertex A.endCorner A.deck ∧
      cornerInRoot t R A.endVertex (A.endCorner+1) A.companionDeck := by
  let j := tagParentSide q.1
  have hA := A.mark
  have hB := A.companionMark
  by_cases h : q.2 = true
  · have h₀ := finiteOrigin_directed_visit_seam_corner_eq t R A.parent A.child j 0 A.adjacent 1 false
    have h₁ := finiteOrigin_directed_visit_seam_corner_eq t R A.parent A.child j 0 A.adjacent 1 true
    simp only [j,Bool.false_eq_true,ite_false,ite_true,zero_add] at h₀ h₁
    simp [h,h₀,h₁] at hA hB
    simp [cornerInRoot,endVertex,endCorner,h]
    exact ⟨hA,hB⟩
  · simp only [h,ite_false] at hA hB
    simp only [cornerInRoot,endVertex,endCorner,h,ite_false]
    exact ⟨hA,hB⟩

/-- Adjacent visits on the real clock use exactly the same frame at
their common original cubic corner, including its two companion sites. -/
theorem cubicJoin {r : List Bool × Bool} {w : ℝ}
    (A : FiniteOriginIndexedRedVisit t R q l u) (B : FiniteOriginIndexedRedVisit t R r u w)
    (hTag : contourVisitEndTag (decode t.val.1 t.val.2) q =
      contourVisitStartTag (decode t.val.1 t.val.2) r)
    (ab : ℝ × ℝ) (hC : vertexAngles (.inl t.val) A.endVertex = some ab)
    (y : ℍ) (hY : finiteOriginKleinDualCenter t R (A.endVertex,1) = klein y) :
    let v := A.endVertex
    let j := A.endCorner
    let P := finiteOriginUnitFrame t R
    let mark (d : R.cusps.lift.group) (k : Fin 3) :=
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(d:SL(2,ℝ))))
        (finiteOriginKleinTileCorner t R (v,1) k) = Complex.I
    A.deck = B.deck ∧ mark A.deck j ∧
      mark A.companionDeck (j+1) ∧ mark B.companionDeck (j+2) ∧
      u = finiteOriginKleinRootAbscissa (P⁻¹*(A.deck:SL(2,ℝ))) (klein y) := by
  intro v j P mark
  have hId := finiteOrigin_cubic_corner_tag_identifies t A.endVertex B.startVertex A.endCorner B.startCorner
    (by rw [hC]; rfl) (A.endTag.trans (hTag.trans B.startTag.symm))
  have hEnd : u = finiteOriginKleinRootAbscissa (P⁻¹*(A.deck:SL(2,ℝ))) (klein y) := by
    rw [←hY]
    exact A.end_eq
  have hStart : u = finiteOriginKleinRootAbscissa (P⁻¹*(B.deck:SL(2,ℝ))) (klein y) := by
    rw [←hY,hId.1]
    exact B.start_eq
  have hB : cornerInRoot t R A.endVertex A.endCorner B.deck := by
    rw [hId.1,hId.2]
    exact B.startMarks.1
  have hComp : cornerInRoot t R A.endVertex (A.endCorner+2) B.companionDeck := by
    rw [hId.1,hId.2]
    exact B.startMarks.2
  have hEq := finiteOrigin_marked_root_lifts_eq_of_same_cubic_abscissa t R A.endVertex
    1 A.deck B.deck A.endCorner y hY A.endMarks.1 hB (by rw [hY,←hEnd,←hStart])
  exact ⟨hEq,A.endMarks.1,A.endMarks.2,hComp,hEnd⟩

/-- The angular turn measured on the two actual adjacent strips. -/
def turn {r : List Bool × Bool} {w : ℝ}
    (A : FiniteOriginIndexedRedVisit t R q l u) (B : FiniteOriginIndexedRedVisit t R r u w) : ℝ :=
  finiteOriginMarkedArcAngle A.toCompanion u - finiteOriginMarkedArcAngle B.toCompanion u

/-- Compute the actual angular turn using the two companion sites in
the shared cubic frame. -/
theorem cubicJoin_turn_eq {r : List Bool × Bool} {w : ℝ}
    (A : FiniteOriginIndexedRedVisit t R q l u) (B : FiniteOriginIndexedRedVisit t R r u w)
    (hTag : contourVisitEndTag (decode t.val.1 t.val.2) q =
      contourVisitStartTag (decode t.val.1 t.val.2) r)
    (ab : ℝ × ℝ) (hC : vertexAngles (.inl t.val) A.endVertex = some ab)
    (y : ℍ) (hY : finiteOriginKleinDualCenter t R (A.endVertex,1) = klein y) :
    let P := finiteOriginUnitFrame t R
    let S (e : R.cusps.lift.group) := P⁻¹*(e:SL(2,ℝ))
    let θ (e f : R.cusps.lift.group) :=
      finiteOriginMarkedArcAngle (S f*(S e)⁻¹) (finiteOriginKleinRootAbscissa (S e) (klein y))
    A.turn B = θ A.deck A.companionDeck-θ A.deck B.companionDeck := by
  intro P S θ
  obtain ⟨hDeck,_,_,_,hReal⟩ := A.cubicJoin B hTag ab hC y hY
  unfold turn FiniteOriginIndexedRedVisit.toCompanion
  dsimp only [θ,S]
  rw [←hDeck]
  exact congrArg (fun s =>
    finiteOriginMarkedArcAngle (S A.companionDeck*(S A.deck)⁻¹) s -
    finiteOriginMarkedArcAngle (S B.companionDeck*(S A.deck)⁻¹) s) hReal

/-- Each individual genuine cubic turn in the exact indexed clock is
strictly positive, including a turn clipped out of a later counting window. -/
theorem cubicJoin_turn_pos {r : List Bool × Bool} {w : ℝ}
    (A : FiniteOriginIndexedRedVisit t R q l u) (B : FiniteOriginIndexedRedVisit t R r u w)
    (hN : 2 ≤ t.val.1.numLeaves)
    (hTag : contourVisitEndTag (decode t.val.1 t.val.2) q =
      contourVisitStartTag (decode t.val.1 t.val.2) r)
    (ab : ℝ × ℝ) (hC : vertexAngles (.inl t.val) A.endVertex = some ab) :
    0 < A.turn B := by
  classical
  let v := A.endVertex
  let j := A.endCorner
  have hSome (k : Fin 3) : ∃ δ, cornerInRoot t R v k δ := by
    obtain ⟨z,a,δ,_,_,hPole,_⟩ := actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hC 1 k
    exact ⟨δ,hPole⟩
  choose c hc using hSome
  obtain ⟨y,a,δ,hY,_⟩ := actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hC 1 j
  obtain ⟨_,hJ,hE,hZ,_⟩ := A.cubicJoin B hTag ab hC y hY
  let src (k : Fin 3) := if k = j then A.deck else c k
  let arr (k : Fin 3) := if k = j then A.companionDeck else c (k+1)
  let dep (k : Fin 3) := if k = j then B.companionDeck else c (k+2)
  have hs (k : Fin 3) : cornerInRoot t R v k (src k) := by
    by_cases h : k = j
    · subst k; simpa only [src,ite_true,cornerInRoot,v,j] using hJ
    · simpa only [src,h,ite_false] using hc k
  have he (k : Fin 3) : cornerInRoot t R v (k+1) (arr k) := by
    by_cases h : k = j
    · subst k; simpa only [arr,ite_true,cornerInRoot,v,j] using hE
    · simpa only [arr,h,ite_false] using hc (k+1)
  have hd (k : Fin 3) : cornerInRoot t R v (k+2) (dep k) := by
    by_cases h : k = j
    · subst k; simpa only [dep,ite_true,cornerInRoot,v,j] using hZ
    · simpa only [dep,h,ite_false] using hc (k+2)
  have hP := (actual_finite_cubic_arc_turn_weights_with_companions
    t R hN v ab hC 1 y hY src arr dep hs he hd).1 j
  rw [A.cubicJoin_turn_eq B hTag ab hC y hY]
  simpa only [src,arr,dep,ite_true] using hP.1

end FiniteOriginIndexedRedVisit

/-- The next original directed visit starts at the exact physical end
marker of the preceding visit at every interior position. -/
theorem finiteOppositeVisitAt_corner_chain (t : FiniteTree) {i : ℕ}
    (hi : i+1 < (finiteContourOppositeVisits t).length) :
    contourVisitEndTag (decode t.1 t.2) (finiteOppositeVisitAt t i) =
      contourVisitStartTag (decode t.1 t.2) (finiteOppositeVisitAt t (i+1)) := by
  have hi₀ : i < (finiteContourOppositeVisits t).length := lt_trans (Nat.lt_succ_self _) hi
  simp only [finiteOppositeVisitAt,List.getElem?_eq_getElem hi₀,List.getElem?_eq_getElem hi,Option.getD_some]
  exact (List.isChain_iff_getElem.mp (contourOppositeVisits_corner_chain (decode t.1 t.2))) i hi

end WP.V5.Brownian.BC
