import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMarkedCycleLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedGauge
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideBaseProposal.Target

/-! The same cyclic operation used in the finite marked code law carries
all actual corners and paired sides with one common lambda gauge. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

def cyclicPort (t : FiniteTree) (v : Vertex (.inl t)) : Equiv.Perm (Fin 3) :=
  successorPortEquiv t.1 ((vertexIndexEquiv t).symm v)

private theorem cyclicLambdaRatioAt (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2)
    (v : Vertex (.inl t)) :
    ∃ a : ℝ, 0 < a ∧ ∀ j,
      vertexLambdas (.inl t) v j = a *
        vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
          (cyclicPort t v j) := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective i
  unfold cyclicPort
  rw [(vertexIndexEquiv t).symm_apply_apply]
  cases i with
  | inl c =>
    let A := actualCubicVertex t c
    let B := actualCubicVertex (successorFiniteTree t) (successorCubicEquiv t.1 c)
    let ab := cubicAngles t.1 t.2 c
    change ∃ a : ℝ, 0 < a ∧ ∀ j,
      vertexLambdas (.inl t) A j = a *
        vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t A)
          (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (.inl c)) j)
    rw [successorGeometricVertex_cubic,successorPort_cubic]
    have hA : vertexAngles (.inl t) A = some ab := actual_vertexAngles_cubic t c
    have hB : vertexAngles (.inl (successorFiniteTree t)) B =
        some (if leftSpineCubic t.1 c then rotateAngles ab else ab) :=
      (actual_vertexAngles_cubic (successorFiniteTree t) (successorCubicEquiv t.1 c)).trans
        (congrArg some (successor_cubicAngles t.1 t.2 c))
    cases hPath : leftSpineCubic t.1 c
    · simp only [hPath,Bool.false_eq_true,ite_false] at hB ⊢
      exact lambda_ratio_of_equal_angles A B (hA.trans hB.symm)
    · simp only [hPath,ite_true] at hB ⊢
      have hc : ValidCode (.inl t) := ht
      exact lambda_ratio_of_rotated_angles hc A B ab (strict_cubicAngles_positive _ _ _ ht c) hA hB
  | inr i =>
    let A := actualLeafVertex t i
    let B := actualLeafVertex (successorFiniteTree t) (successorLeafEquiv t.1 i)
    change ∃ a : ℝ, 0 < a ∧ ∀ j,
      vertexLambdas (.inl t) A j = a *
        vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t A)
          (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (.inr i)) j)
    have hp : successorPortEquiv t.1 (vertexPartitionEquiv t.1 (.inr i)) = Equiv.refl _ := by
      simp only [successorPortEquiv,vertexOnReversedPath,Equiv.symm_apply_apply,
        Sum.elim_inr,Bool.false_eq_true,ite_false]
    rw [hp,successorGeometricVertex_leaf]
    exact lambda_ratio_of_equal_angles A B ((actual_vertexAngles_leaf t i).trans
      (actual_vertexAngles_leaf (successorFiniteTree t) (successorLeafEquiv t.1 i)).symm)

/-- The physical cyclic successor has a single positive lambda ratio
valid at every vertex and every actual corresponding side. -/
theorem cyclicLambdaCommonGauge (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2) :
    ∃ a : ℝ, 0 < a ∧ ∀ (v : Vertex (.inl t)) (j : Fin 3),
      vertexLambdas (.inl t) v j = a *
        vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
          (cyclicPort t v j) := by
  let t' := successorFiniteTree t
  let e := successorGeometricVertexEquiv t
  let f (w : Vertex (.inl t')) (k : Fin 3) :=
    vertexLambdas (.inl t) (e.symm w) ((cyclicPort t (e.symm w)).symm k)
  have ht' : ValidCode (.inl t') := (successorCoordinates_free_iff t.1 t.2).mpr ht
  have hLocal (w : Vertex (.inl t')) :
      ∃ a : ℝ, 0 < a ∧ ∀ k, f w k = a * vertexLambdas (.inl t') w k := by
    obtain ⟨a,ha,h⟩ := cyclicLambdaRatioAt t ht (e.symm w)
    refine ⟨a,ha,fun k => ?_⟩
    have hh := h ((cyclicPort t (e.symm w)).symm k)
    change f w k = a * vertexLambdas (.inl t') (e (e.symm w))
      ((cyclicPort t (e.symm w)) ((cyclicPort t (e.symm w)).symm k)) at hh
    rwa [e.apply_symm_apply,Equiv.apply_symm_apply] at hh
  have hEdge (v w : Vertex (.inl t')) (j k : Fin 3) (h : Paired (.inl t') v j w k) :
      f v j = f w k := by
    let a := e.symm v
    let b := e.symm w
    let j' := (cyclicPort t a).symm j
    let k' := (cyclicPort t b).symm k
    have hP : Paired (.inl t') (e a) (cyclicPort t a j') (e b) (cyclicPort t b k') := by
      dsimp only [a,b,j',k']
      rw [e.apply_symm_apply,e.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h
    exact actual_Paired_lambda (.inl t) ht a j' b k'
      ((actual_successor_Paired t a j' b k').mp hP)
  obtain ⟨a,ha,h⟩ := exists_common_lambda_gauge (.inl t') ht' f hLocal hEdge
  refine ⟨a,ha,fun v j => ?_⟩
  have hh := h (e v) (cyclicPort t v j)
  change vertexLambdas (.inl t) (e.symm (e v))
    ((cyclicPort t (e.symm (e v))).symm (cyclicPort t v j)) =
    a * vertexLambdas (.inl t') (e v) (cyclicPort t v j) at hh
  rwa [e.symm_apply_apply,Equiv.symm_apply_apply] at hh

private def cyclicInverseRotation (t : FiniteTree) (v : Vertex (.inl t)) : Fin 3 :=
  if vertexOnReversedPath t.1 ((vertexIndexEquiv t).symm v) then 2 else 0

private theorem cyclicInverseRotation_port (t : FiniteTree) (v : Vertex (.inl t)) (j : Fin 3) :
    turnSide (cyclicInverseRotation t v) (cyclicPort t v j) = j := by
  unfold cyclicInverseRotation cyclicPort successorPortEquiv
  split
  · fin_cases j <;> decide
  · rfl

private theorem turnSide_add_rotation (r s j : Fin 3) :
    turnSide (r+s) j = turnSide r (turnSide s j) := by
  fin_cases r <;> fin_cases s <;> fin_cases j <;> decide

theorem cyclicMarkedCode_vertex (q : MarkedCode) :
    finiteMarkedVertex (cyclicMarkedCode q) =
      successorGeometricVertexEquiv (forgetMark q) (finiteMarkedVertex q) := by
  let t := forgetMark q
  let i := q.2.2.1
  change vertexIndexEquiv (successorFiniteTree t)
    (vertexPartitionEquiv (successorShape t.1) (cyclicMarkIndex t.1 i)) =
    successorGeometricVertexEquiv t (vertexIndexEquiv t (vertexPartitionEquiv t.1 i))
  rw [successorGeometricVertex_indexed]
  unfold successorVertexIndexEquiv
  change _ = vertexIndexEquiv (successorFiniteTree t) (vertexPartitionEquiv (successorShape t.1)
    (cyclicMarkIndex t.1 ((vertexPartitionEquiv t.1).symm (vertexPartitionEquiv t.1 i))))
  rw [Equiv.symm_apply_apply]

theorem cyclicMarkedCode_port (q : MarkedCode) :
    finiteMarkedPort (cyclicMarkedCode q) =
      cyclicPort (forgetMark q) (finiteMarkedVertex q) (finiteMarkedPort q) := by
  rcases q with ⟨s,x,i,j,z⟩
  let t : FiniteTree := ⟨s,x⟩
  change _ = successorPortEquiv s
    ((vertexIndexEquiv t).symm (vertexIndexEquiv t (vertexPartitionEquiv s i))) _
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl c =>
    rw [successorPort_cubic]
    apply Fin.ext
    change ((cyclicMarkCorner s (.inl c)) j).val =
      ((if leftSpineCubic s c then (finRotate 3).symm else Equiv.refl _) (⟨j.val,j.isLt⟩ : Fin 3)).val
    unfold cyclicMarkCorner
    rfl
  | inr i =>
    have h : successorPortEquiv s (vertexPartitionEquiv s (.inr i)) = Equiv.refl _ := by
      simp only [successorPortEquiv,vertexOnReversedPath,Equiv.symm_apply_apply,
        Sum.elim_inr,Bool.false_eq_true,ite_false]
    rw [h]
    rfl

private theorem cyclicCode_leaf (t : FiniteTree) (v : Vertex (.inl t)) :
    IsLeaf (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v) ↔
      IsLeaf (.inl t) v := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective i
  cases i with
  | inl c =>
    change IsLeaf _ (successorGeometricVertexEquiv t (actualCubicVertex t c)) ↔
      IsLeaf _ (actualCubicVertex t c)
    rw [successorGeometricVertex_cubic]
    change vertexAngles (.inl (successorFiniteTree t)) _ = none ↔ vertexAngles (.inl t) _ = none
    rw [show vertexAngles (.inl t) (actualCubicVertex t c) = _ from actual_vertexAngles_cubic t c,
      show vertexAngles (.inl (successorFiniteTree t))
          (actualCubicVertex (successorFiniteTree t) (successorCubicEquiv t.1 c)) = _
        from actual_vertexAngles_cubic (successorFiniteTree t) _]
    simp only [Option.some_ne_none]
  | inr i =>
    change IsLeaf _ (successorGeometricVertexEquiv t (actualLeafVertex t i)) ↔
      IsLeaf _ (actualLeafVertex t i)
    rw [successorGeometricVertex_leaf]
    exact iff_of_true (actual_vertexAngles_leaf (successorFiniteTree t) _) (actual_vertexAngles_leaf t i)

open FiniteAnySideBaseProposal

/-- The complete original deterministic forest representation follows the
same marked vertex and corner when the actual initial leaf is advanced. -/
theorem cyclicMarkedCode_forestBase (q : MarkedCode) (d : FiniteForestSeed)
    (ht : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (h : FiniteMarkedForestBaseRepresents q d) :
    FiniteMarkedForestBaseRepresents (cyclicMarkedCode q) d := by
  obtain ⟨hPatch,hCount,e,r,a,ha,hLeaf,hPair,hL,hV,hCorner⟩ := h
  let t := forgetMark q
  let T := forgetMark (cyclicMarkedCode q)
  let E : Vertex (.inl t) ≃ Vertex (.inl T) := successorGeometricVertexEquiv t
  let e' : Vertex (.inl T) ≃ GraftVertex (finiteGraftedData d) := E.symm.trans e
  let r' (v : Vertex (.inl T)) := r (E.symm v) + cyclicInverseRotation t (E.symm v)
  have hPort (v : Vertex (.inl t)) (j : Fin 3) : turnSide (r' (E v)) (cyclicPort t v j) =
      turnSide (r v) j := by
    dsimp only [r']
    rw [E.symm_apply_apply,turnSide_add_rotation,cyclicInverseRotation_port]
  have hE (v : Vertex (.inl t)) : e' (E v) = e v := by
    dsimp only [e',Equiv.trans_apply]
    rw [E.symm_apply_apply]
  obtain ⟨b,hb,hGauge⟩ := cyclicLambdaCommonGauge t ht
  have hNewSize : (cyclicMarkedCode q).1.numLeaves = q.1.numLeaves :=
    successor_numLeaves _
  refine ⟨hPatch,hCount.trans (congrArg (· + 1) hNewSize.symm),e',r',a*b,mul_pos ha hb,
    ?_,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := E.surjective v
    change IsLeaf (.inl T) (E v) ↔ forestLeaf d (e' (E v))
    rw [hE]
    exact (cyclicCode_leaf t v).trans (hLeaf v)
  · intro v w j k
    obtain ⟨v,rfl⟩ := E.surjective v
    obtain ⟨w,rfl⟩ := E.surjective w
    obtain ⟨j,rfl⟩ := (cyclicPort t v).surjective j
    obtain ⟨k,rfl⟩ := (cyclicPort t w).surjective k
    change Paired (.inl T) (E v) (cyclicPort t v j) (E w) (cyclicPort t w k) ↔ _
    rw [hE,hE,hPort,hPort]
    exact (actual_successor_Paired t v j w k).trans (hPair v w j k)
  · intro v j
    obtain ⟨v,rfl⟩ := E.surjective v
    obtain ⟨j,rfl⟩ := (cyclicPort t v).surjective j
    change _ = a * b * vertexLambdas (.inl T) (E v) (cyclicPort t v j)
    rw [hE,hPort,hL,hGauge,mul_assoc]
    rfl
  · rw [cyclicMarkedCode_vertex]
    exact (hE _).trans hV
  · rw [cyclicMarkedCode_vertex,cyclicMarkedCode_port]
    exact (hPort _ _).trans hCorner

end WP.V5.Brownian.BC.FiniteForestCoding
