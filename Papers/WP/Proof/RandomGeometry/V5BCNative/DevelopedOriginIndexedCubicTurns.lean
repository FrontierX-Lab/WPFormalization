import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCompleteStripArea

/-! The three counted turns at an actual cubic address use precisely
the strip matrices of its three successive original clock joins. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem read_finiteOppositeVisitAt {t : FiniteTree} {i : ℕ} {q : List Bool × Bool}
    (h : (finiteContourOppositeVisits t)[i]? = some q) : finiteOppositeVisitAt t i = q := by
  simp [finiteOppositeVisitAt,h]

private theorem tagParent_snoc_original (p : List Bool) (b : Bool) :
    tagParent (p++[b]) = some p := by
  cases p with
  | nil => rfl
  | cons a p =>
    change some (((a::p)++[b]).dropLast) = some (a::p)
    rw [List.dropLast_concat]

/-- The actual finite row reads the endpoint address and corner of
entering its declared original child. -/
theorem FiniteOriginIndexedRedVisit.end_entering
    {t : StrictFiniteTree 0} {R : FiniteRealization t.val} {q : List Bool × Bool}
    {l u : ℝ} (A : FiniteOriginIndexedRedVisit t R q l u) {p : List Bool}
    (h : q = (p,true)) : A.endVertex.val = some p ∧ A.endCorner = 0 := by
  have hDir := congrArg (fun w : List Bool × Bool => w.2) h
  have hAddr := congrArg (fun w : List Bool × Bool => w.1) h
  simp [FiniteOriginIndexedRedVisit.endVertex,FiniteOriginIndexedRedVisit.endCorner,A.child_eq,hDir,hAddr]

/-- A returning visit from the actual left/right child joins its
parent's corresponding numbered corner. -/
theorem FiniteOriginIndexedRedVisit.end_returning_from_child
    {t : StrictFiniteTree 0} {R : FiniteRealization t.val} {q : List Bool × Bool}
    {l u : ℝ} (A : FiniteOriginIndexedRedVisit t R q l u) {p : List Bool} {b : Bool}
    (h : q = (p++[b],false)) :
    A.endVertex.val = some p ∧ A.endCorner = (if b then 2 else 1) := by
  have hDir := congrArg (fun w : List Bool × Bool => w.2) h
  have hAddr := congrArg (fun w : List Bool × Bool => w.1) h
  cases b <;> simp [FiniteOriginIndexedRedVisit.endVertex,FiniteOriginIndexedRedVisit.endCorner,
    A.parent_eq,hDir,hAddr,tagParent_snoc_original,tagParentSide]

/-- The address charts and the original decoded finite tree give the
same pair of real angles at a cubic vertex. -/
theorem finiteOrigin_vertexAngles_of_owned_address (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (p : List Bool) (hV : v.val = some p) :
    vertexAngles (.inl t.val) v = (treeAfter (decode t.val.1 t.val.2) p).bind treeRootAngles := by
  unfold vertexAngles
  rw [hV]
  change (trace (.inl t.val) p).bind (fun q => nodeAngles (.inl t.val) q.1) = _
  rw [nodeAngles_projectTraceTree,projectTraceTree_trace]

/-- The actual indexed area weights of the three original turns at any
cubic address sum to π. Each companion frame is tied to its own visit. -/
theorem actual_finite_indexed_cubic_turn_sum
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ)
    (rows : (m : Fin (finiteContourOppositeVisits t.val).length) →
      FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val m) (x m.val) (x (m.val+1)))
    (p : List Bool) (ab : ℝ × ℝ) (L R' : AngleTree) (i j k : ℕ)
    (hTree : treeAfter (decode t.val.1 t.val.2) p = some (.node ab L R'))
    (hI : (finiteContourOppositeVisits t.val)[i]? = some (p,true))
    (hI' : (finiteContourOppositeVisits t.val)[i+1]? = some (p++[true],true))
    (hJ : (finiteContourOppositeVisits t.val)[j]? = some (p++[true],false))
    (hJ' : (finiteContourOppositeVisits t.val)[j+1]? = some (p++[false],true))
    (hK : (finiteContourOppositeVisits t.val)[k]? = some (p++[false],false))
    (hK' : (finiteContourOppositeVisits t.val)[k+1]? = some (p,false)) :
    finiteOriginIndexedTurnWeight rows i + finiteOriginIndexedTurnWeight rows j +
      finiteOriginIndexedTurnWeight rows k = Real.pi := by
  classical
  let D := (finiteContourOppositeVisits t.val).length
  have hi : i+1 < D := (List.getElem?_eq_some_iff.mp hI').1
  have hj : j+1 < D := (List.getElem?_eq_some_iff.mp hJ').1
  have hk : k+1 < D := (List.getElem?_eq_some_iff.mp hK').1
  let m : Fin 3 → {n : ℕ // n+1 < D} := ![⟨i,hi⟩,⟨k,hk⟩,⟨j,hj⟩]
  let A (a : Fin 3) := rows ⟨(m a).val,lt_trans (Nat.lt_succ_self _) (m a).property⟩
  let B (a : Fin 3) := rows ⟨(m a).val+1,(m a).property⟩
  have hRead (a : Fin 3) : (A a).endVertex.val = some p ∧ (A a).endCorner = a := by
    fin_cases a
    · exact (A 0).end_entering (read_finiteOppositeVisitAt hI)
    · exact (A 1).end_returning_from_child (read_finiteOppositeVisitAt hK)
    · exact (A 2).end_returning_from_child (read_finiteOppositeVisitAt hJ)
  let v := (A 0).endVertex
  have hV (a : Fin 3) : (A a).endVertex = v := Subtype.ext ((hRead a).1.trans (hRead 0).1.symm)
  have hC : vertexAngles (.inl t.val) v = some ab := by
    rw [finiteOrigin_vertexAngles_of_owned_address t v p (hRead 0).1,hTree]
    rfl
  obtain ⟨y,d,δ,hY,_⟩ := actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hC 1 0
  let P := finiteOriginUnitFrame t R
  let S (e : R.cusps.lift.group) := P⁻¹*(e:SL(2,ℝ))
  let mark (a : Fin 3) (f : R.cusps.lift.group) :=
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S f))
      (finiteOriginKleinTileCorner t R (v,1) a) = Complex.I
  let θ (e f : R.cusps.lift.group) :=
    finiteOriginMarkedArcAngle (S f*(S e)⁻¹) (finiteOriginKleinRootAbscissa (S e) (klein y))
  let src (a : Fin 3) := (A a).deck
  let arr (a : Fin 3) := (A a).companionDeck
  let dep (a : Fin 3) := (B a).companionDeck
  have hTag (a : Fin 3) :=
    finiteOppositeVisitAt_corner_chain t.val (m a).property
  have hAngle (a : Fin 3) : (A a).turn (B a) = θ (src a) (arr a)-θ (src a) (dep a) :=
    (A a).cubicJoin_turn_eq (B a) (hTag a) ab ((hV a).symm ▸ hC) y ((hV a).symm ▸ hY)
  have hMark (a : Fin 3) : mark a (src a) ∧ mark (a+1) (arr a) ∧ mark (a+2) (dep a) := by
    obtain ⟨_,hS,hArr,hDep,_⟩ := (A a).cubicJoin (B a) (hTag a) ab ((hV a).symm ▸ hC)
      y ((hV a).symm ▸ hY)
    simpa only [mark,src,arr,dep,S,P,hV a,(hRead a).2] using And.intro hS (And.intro hArr hDep)
  have hPi := (actual_finite_cubic_arc_turn_weights_with_companions
    t R hN v ab hC 1 y hY src arr dep (fun a => (hMark a).1)
      (fun a => (hMark a).2.1) (fun a => (hMark a).2.2)).2
  change (∑ a : Fin 3, (θ (src a) (arr a)-θ (src a) (dep a))) = Real.pi at hPi
  simp_rw [←hAngle] at hPi
  rw [Fin.sum_univ_three] at hPi
  have hW (a : Fin 3) : finiteOriginIndexedTurnWeight rows (m a).val = (A a).turn (B a) := by
    rw [finiteOriginIndexedTurnWeight,dite_eq_left (m a).property]
  rw [←hW 0,←hW 1,←hW 2] at hPi
  change finiteOriginIndexedTurnWeight rows i +
    finiteOriginIndexedTurnWeight rows k + finiteOriginIndexedTurnWeight rows j = Real.pi at hPi
  linarith only [hPi]

end WP.V5.Brownian.BC
