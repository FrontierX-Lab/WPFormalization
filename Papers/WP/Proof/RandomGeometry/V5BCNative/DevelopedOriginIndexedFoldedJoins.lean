import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedCubicTurns
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedFoldedTurnCompatibility

/-! Classify all remaining interior joins as the exact original folded
leaf turns; the implicit root is only the two exterior clock ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common FirstCut CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem finiteContourOppositeVisit_not_closing_root (t : FiniteTree) {i : ℕ}
    (hi : i+1 < (finiteContourOppositeVisits t).length) :
    finiteOppositeVisitAt t i ≠ ([],false) := by
  let D := (finiteContourOppositeVisits t).length
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t
  have hLast : (finiteContourOppositeVisits t)[D-1]? = some ([],false) := by
    change (finiteContourOppositeVisits t)[(finiteContourOppositeVisits t).length-1]? = _
    rw [←List.getLast?_eq_getElem?]
    exact (contourOppositeVisits_head_last _).2
  have hL : finiteOppositeVisitAt t (D-1) = ([],false) := by
    simp [finiteOppositeVisitAt,hLast]
  intro he
  have hI := finiteOppositeVisitAt_inj_on_indices (t:=t) (i:=i) (j:=D-1)
    (show i < D by omega) (show D-1 < D by omega) (he.trans hL.symm)
  omega

private theorem end_tag_some_unless_closing_root (T : AngleTree) (q : List Bool × Bool)
    (hq : q ≠ ([],false)) : contourVisitEndTag T q ≠ none := by
  rcases q with ⟨p,b⟩
  cases b
  · cases p with
    | nil => exact (hq rfl).elim
    | cons a p => simp [contourVisitEndTag,contourCornerTag,tagParent]
  · simp [contourVisitEndTag,contourCornerTag]

private theorem cube_parent_of_addressed_child {t : StrictFiniteTree 0}
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (p : List Bool) (hp : v.val = some p) :
    (vertexAngles (.inl t.val) v).isSome := by
  obtain ⟨_,s,hs,hEdge⟩ := hSide
  rcases hEdge with ⟨_,hNone,_⟩ | ⟨r,b,hR,hr,_⟩
  · rw [hp] at hNone
    contradiction
  · have eq : r = p := Option.some.inj (hr.symm.trans hp)
    subst r
    have hAddr : ValidAddress (.inl t.val) s := by
      have h := w.property
      rw [hs] at h
      exact h
    let T := decode t.val.1 t.val.2
    have hLeaf := (finiteContourAddresses_iff t.val s).mpr hAddr
    rw [mem_contourAddresses_iff,hR] at hLeaf
    change (treeAfter T (p++[b])).isSome = true at hLeaf
    have hChild : treeAfter T (p++[b]) = (treeAfter T p).bind (treeChild b) := by
      simp only [treeAfter,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hChild] at hLeaf
    rw [finiteOrigin_vertexAngles_of_owned_address t v p hp]
    cases hT : treeAfter T p with
    | none => simp [hT] at hLeaf
    | some U =>
      cases U with
      | nil => simp [hT,treeChild] at hLeaf
      | node ab L R => rfl

/-- Every noncubic interior join of the exact original directed list is
the leaf's actual entering/returning pair and has its true folded address. -/
theorem finiteOriginIndexed_non_cubic_join_is_folded (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (x : ℕ → ℝ)
    (rows : (m : Fin (finiteContourOppositeVisits t.val).length) →
      FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val m) (x m.val) (x (m.val+1)))
    (i : ℕ) (hi : i+1 < (finiteContourOppositeVisits t.val).length) :
    let A := rows ⟨i,lt_trans (Nat.lt_succ_self _) hi⟩
    vertexAngles (.inl t.val) A.endVertex = none →
    ∃ p, treeAfter (decode t.val.1 t.val.2) p = some .nil ∧
      (finiteContourOppositeVisits t.val)[i]? = some (p,true) ∧
      (finiteContourOppositeVisits t.val)[i+1]? = some (p,false) := by
  intro A hFold
  let B := rows ⟨i+1,hi⟩
  let q := finiteOppositeVisitAt t.val i
  let r := finiteOppositeVisitAt t.val (i+1)
  let T := decode t.val.1 t.val.2
  have hChain := finiteOppositeVisitAt_corner_chain t.val hi
  have hNe : contourVisitEndTag T q ≠ none := end_tag_some_unless_closing_root T q
    (finiteContourOppositeVisit_not_closing_root t.val hi)
  have ht : finiteOriginRedVertexCornerTag t A.endVertex A.endCorner =
      finiteOriginRedVertexCornerTag t B.startVertex B.startCorner :=
    A.endTag.trans (hChain.trans B.startTag.symm)
  have hEq : A.endVertex = B.startVertex := Subtype.ext (by
    have hh := congrArg (Option.map Prod.fst) ht
    simpa [finiteOriginRedVertexCornerTag,Option.map_map,Function.comp_def] using hh)
  have hV : A.endVertex.val ≠ none := by
    intro h
    apply hNe
    rw [←A.endTag]
    simp [finiteOriginRedVertexCornerTag,h]
  have hQ : q.2 = true := by
    cases h : q.2
    · have hParent : A.endVertex = A.parent := by
        change (if q.2 then A.child else A.parent) = A.parent
        simp [h]
      rw [hParent] at hV hFold
      obtain ⟨p,hp⟩ := Option.ne_none_iff_exists.mp hV
      have hp' := cube_parent_of_addressed_child A.parent A.child _ _ A.adjacent p hp.symm
      rw [hFold] at hp'
      exact (Bool.false_ne_true hp').elim
    · rfl
  have hR : r.2 = false := by
    cases h : r.2
    · rfl
    · have hParent : B.startVertex = B.parent := by
        change (if r.2 then B.parent else B.child) = B.parent
        simp [h]
      rw [hEq,hParent] at hV hFold
      obtain ⟨p,hp⟩ := Option.ne_none_iff_exists.mp hV
      have hp' := cube_parent_of_addressed_child B.parent B.child _ _ B.adjacent p hp.symm
      rw [hFold] at hp'
      exact (Bool.false_ne_true hp').elim
  have hAChild : A.endVertex.val = some q.1 := by
    change (if q.2 then A.child else A.parent).val = some q.1
    rw [if_pos hQ]
    exact A.child_eq
  have hBChild : B.startVertex.val = some r.1 := by
    change (if r.2 then B.parent else B.child).val = some r.1
    rw [if_neg (by simp [hR])]
    exact B.child_eq
  have hSame := Option.some.inj (hAChild.symm.trans ((congrArg Subtype.val hEq).trans hBChild))
  have hActual := finiteOrigin_vertexAngles_of_owned_address t A.endVertex q.1 hAChild
  rw [hFold] at hActual
  have hAddr : (treeAfter T q.1).isSome = true := by
    have h := finiteContourOppositeVisits_valid_address t.val q
      (finiteOppositeVisitAt_mem (show i < _ from lt_trans (Nat.lt_succ_self _) hi))
    exact (mem_contourAddresses_iff T q.1).mp ((finiteContourAddresses_iff _ _).mpr h)
  have hDecoded : treeAfter T q.1 = some .nil := by
    cases h : treeAfter T q.1 with
    | none => simp [h] at hAddr
    | some U =>
      cases U with
      | nil => rfl
      | node ab L R =>
        change none = (treeAfter T q.1).bind treeRootAngles at hActual
        rw [h] at hActual
        contradiction
  have hget (j : ℕ) (hj : j < (finiteContourOppositeVisits t.val).length) :
      (finiteContourOppositeVisits t.val)[j]? = some (finiteOppositeVisitAt t.val j) := by
    simp only [finiteOppositeVisitAt,List.getElem?_eq_getElem hj,Option.getD_some]
  refine ⟨q.1,hDecoded,?_,?_⟩
  · exact (hget i (lt_trans (Nat.lt_succ_self _) hi)).trans (congrArg some (Prod.ext rfl hQ))
  · exact (hget (i+1) hi).trans (congrArg some (Prod.ext hSame.symm hR))

/-- The exact folded turn joins the two actual strips at the same
ideal cusp. Their angular contribution is π in their own frames. -/
theorem actual_finite_indexed_folded_turn_weight
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x)
    (rows : (m : Fin (finiteContourOppositeVisits t.val).length) →
      FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val m) (x m.val) (x (m.val+1)))
    (p : List Bool) (i : ℕ) (hTree : treeAfter (decode t.val.1 t.val.2) p = some .nil)
    (hI : (finiteContourOppositeVisits t.val)[i]? = some (p,true))
    (hI' : (finiteContourOppositeVisits t.val)[i+1]? = some (p,false)) :
    finiteOriginIndexedTurnWeight rows i = Real.pi := by
  let D := (finiteContourOppositeVisits t.val).length
  have hi : i+1 < D := (List.getElem?_eq_some_iff.mp hI').1
  let A := rows ⟨i,lt_trans (Nat.lt_succ_self _) hi⟩
  let B := rows ⟨i+1,hi⟩
  have hQ : finiteOppositeVisitAt t.val i = (p,true) := by simp [finiteOppositeVisitAt,hI]
  have hR : finiteOppositeVisitAt t.val (i+1) = (p,false) := by simp [finiteOppositeVisitAt,hI']
  have hQ1 := congrArg (fun q : List Bool × Bool => q.1) hQ
  have hQ2 := congrArg (fun q : List Bool × Bool => q.2) hQ
  have hR1 := congrArg (fun q : List Bool × Bool => q.1) hR
  have hR2 := congrArg (fun q : List Bool × Bool => q.2) hR
  let v := A.parent
  let w := A.child
  let j := tagParentSide p
  have hv : B.parent = v := Subtype.ext (by
    change B.parent.val = A.parent.val
    rw [B.parent_eq,A.parent_eq,hQ1,hR1])
  have hw : B.child = w := Subtype.ext (by
    change B.child.val = A.child.val
    rw [B.child_eq,A.child_eq,hQ1,hR1])
  have hSide : AdjacentSides (.inl t.val) v j w 0 := by
    have h := A.adjacent
    rw [hQ1] at h
    exact h
  have hLeaf : vertexAngles (.inl t.val) w = none := by
    have he : w.val = some p := A.child_eq.trans (congrArg some hQ1)
    rw [finiteOrigin_vertexAngles_of_owned_address t w p he,hTree]
    rfl
  have hCubic : (vertexAngles (.inl t.val) v).isSome := by
    rcases actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j 0 hSide with h | h
    · exact h
    · rw [hLeaf] at h
      contradiction
  obtain ⟨ab,hab⟩ := Option.isSome_iff_exists.mp hCubic
  obtain ⟨y,d,δ,hY,_⟩ := actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hab 1 0
  let p₀ := finiteOriginKleinDualCenter t R (w,1)
  have hNorm : ‖p₀‖ = 1 := by
    have h := (actual_finite_atlas_plane_eq_dual_support t R (w,1)).2.2
    simp only [hLeaf] at h
    rw [show p₀ = finiteOriginKleinTileCorner t R (w,1) 2 from h]
    exact finiteOriginKleinTileCorner_norm t R (w,1) 2
  let P := finiteOriginUnitFrame t R
  let S := P⁻¹*(B.deck:SL(2,ℝ))
  let T := P⁻¹*(A.deck:SL(2,ℝ))
  let G := finiteOriginKleinTileCorner t R (v,1)
  have hS : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I := by
    simpa only [hR2,Bool.false_eq_true,ite_false,hR1,hv] using B.mark
  have hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I := by
    simpa only [hQ2,ite_true,hQ1] using A.mark
  have hS' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(A.companionDeck:SL(2,ℝ))))
      (G j) = Complex.I := by simpa only [hQ2,ite_true,hQ1] using A.companionMark
  have hT' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(B.companionDeck:SL(2,ℝ))))
      (G (j+1)) = Complex.I := by
    simpa only [hR2,Bool.false_eq_true,ite_false,hR1,hv] using B.companionMark
  have hL : x i = (T • y).re := by
    have hYA : finiteOriginKleinDualCenter t R (A.parent,1) = klein y := hY
    simpa only [hQ2,ite_true,hYA,finiteOriginKleinRootAbscissa_finite] using A.start_eq
  have hU : x (i+1+1) = (S • y).re := by
    simpa only [hR2,Bool.false_eq_true,ite_false,hv,hY,finiteOriginKleinRootAbscissa_finite] using B.end_eq
  have hs : x (i+1) = finiteOriginKleinRootAbscissa T p₀ := by
    simpa only [hQ2,ite_true] using A.end_eq
  have hr : x (i+1) = finiteOriginKleinRootAbscissa S p₀ := by
    simpa only [hR2,Bool.false_eq_true,ite_false,hw] using B.start_eq
  have hLt₀ : (T • y).re < finiteOriginKleinRootAbscissa T p₀ :=
    hL ▸ hs ▸ hx (Nat.lt_succ_self i)
  have hLt₁ : finiteOriginKleinRootAbscissa S p₀ < (S • y).re :=
    hr ▸ hU ▸ hx (Nat.lt_succ_self (i+1))
  have hAngle := (actual_finite_folded_arc_turn_weight_with_companions t R hN v w j 0 hSide
    1 B.deck A.deck A.companionDeck B.companionDeck y p₀ hNorm (Or.inl ⟨hY,rfl⟩)
    hS hT hS' hT').2 ⟨hLt₀,hLt₁⟩
  change finiteOriginMarkedArcAngle A.toCompanion (finiteOriginKleinRootAbscissa T p₀) -
    finiteOriginMarkedArcAngle B.toCompanion (finiteOriginKleinRootAbscissa S p₀) = Real.pi at hAngle
  change finiteOriginIndexedTurnWeight rows i = _
  rw [finiteOriginIndexedTurnWeight,dite_eq_left hi]
  simpa only [FiniteOriginIndexedRedVisit.turn,←hs,←hr] using hAngle

/-- Angular contributions of all interior actual original joins are
nonnegative. Outside the original finite list the turn weight is zero. -/
theorem actual_finite_indexed_turn_weight_nonneg
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x)
    (rows : (m : Fin (finiteContourOppositeVisits t.val).length) →
      FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val m) (x m.val) (x (m.val+1)))
    (i : ℕ) : 0 ≤ finiteOriginIndexedTurnWeight rows i := by
  by_cases hi : i+1 < (finiteContourOppositeVisits t.val).length
  · let A := rows ⟨i,lt_trans (Nat.lt_succ_self _) hi⟩
    let B := rows ⟨i+1,hi⟩
    cases h : vertexAngles (.inl t.val) A.endVertex with
    | none =>
      obtain ⟨p,hTree,hI,hI'⟩ := finiteOriginIndexed_non_cubic_join_is_folded t R x rows i hi h
      rw [actual_finite_indexed_folded_turn_weight t R hN x hx rows p i hTree hI hI']
      exact Real.pi_pos.le
    | some ab =>
      have hP := A.cubicJoin_turn_pos B hN (finiteOppositeVisitAt_corner_chain t.val hi) ab h
      simpa only [finiteOriginIndexedTurnWeight,dite_eq_left hi] using hP.le
  · simp only [finiteOriginIndexedTurnWeight,dite_eq_right hi,le_refl]

end WP.V5.Brownian.BC
