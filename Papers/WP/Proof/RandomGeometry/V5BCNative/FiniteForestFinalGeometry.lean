import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedWholePairing

/-! The original cyclic angle and lambda comparison for the entire
assembled forest. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

def forestVertexAngles (d : FiniteForestSeed) :
    GraftVertex (finiteGraftedData d) → Option (ℝ × ℝ) :=
  Sum.elim (fun i => vertexAngles (patchCode (finiteGraftedData d))
    (patchVertex (finiteGraftedData d) i))
    (fun q => vertexAngles (.inl (d.2.2 q.1)) q.2.val)

private theorem cast_node_angles {t u : FiniteTree} (h : t = u) (v : NodeIndex t.1) :
    vertexAngles (.inl u)
      (vertexIndexEquiv u (.inr (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) h) v))) =
        vertexAngles (.inl t) (vertexIndexEquiv t (.inr v)) := by
  cases h
  rfl

private theorem forestSlotAngles (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (v : NodeIndex (forestSlotTree d i).1) :
    forestVertexAngles d (forestGraftTagVertex d (.inr ⟨i,v⟩)) =
      vertexAngles (.inl (forestSlotTree d i)) (vertexIndexEquiv (forestSlotTree d i) (.inr v)) := by
  classical
  by_cases h : d.1.redLeaf = some i
  · rw [forestGraftTagVertex_red d i h]
    change vertexAngles (.inl ⟨d.1.shape,d.2.1.1⟩)
      (vertexIndexEquiv ⟨d.1.shape,d.2.1.1⟩ (vertexPartitionEquiv d.1.shape
        (.inr (redPieceLeaf d.1 (exactRedPiece d.1 i h))))) = _
    rw [actual_vertexAngles_leaf]
    rw [← cast_node_angles (forestSlotTree_red d i h) v]
    rfl
  · rw [forestGraftTagVertex_black d i h]
    change vertexAngles (.inl (d.2.2 ⟨i,h⟩))
      (realNodeVertexEquiv (d.2.2 ⟨i,h⟩)
        (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) (forestSlotTree_black d i h)) v)).val = _
    rw [realNodeVertexEquiv_val]
    exact cast_node_angles (forestSlotTree_black d i h) v

private theorem forestHalfVertexAngles (d : FiniteForestSeed) (v : ForestHalfIndex d) :
    forestVertexAngles d (forestHalfVertexEquiv d v) =
      (Sum.elim (fun z => vertexAngles (.inl (forestUpTree d))
        (vertexIndexEquiv (forestUpTree d) (.inr z)))
        (fun z => vertexAngles (.inl (forestDownTree d))
          (vertexIndexEquiv (forestDownTree d) (.inr z)))) v := by
  cases v with
  | inl v => exact forestSlotAngles d (.inl ()) v
  | inr v =>
    let s := d.1.shape
    let x := d.2.1.1
    let t (i : LeafNodeIndex s) := (forestDownTrees d i).1
    let y (i : LeafNodeIndex s) := (forestDownTrees d i).2
    let E := graftNodeIndexEquiv s t
    obtain ⟨v,rfl⟩ := E.symm.surjective v
    cases v with
    | inl c =>
      have he : forestPatchHalfIndex d (embedCubic s c) = .inr (E.symm (.inl c)) := by
        change Sum.inr (E.symm (graftSkeletonNode s t (embedCubicNode s c))) = _
        rw [graftSkeletonNode_cubic]
      change forestVertexAngles d (forestHalfVertexEquiv d (.inr (E.symm (.inl c)))) =
        vertexAngles (.inl (forestDownTree d)) (vertexIndexEquiv (forestDownTree d) (.inr (E.symm (.inl c))))
      rw [← he,forestHalfVertexEquiv_patch]
      have h := forestLiftPatchVertex_interior d (.inl c)
      change forestLiftPatchVertex d (vertexPartitionEquiv s (.inl c)) = _ at h
      rw [vertexPartition_cubic] at h
      change forestLiftPatchVertex d (embedCubic s c) = _ at h
      rw [h]
      change vertexAngles (.inl ⟨s,x⟩)
        (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl c))) = _
      rw [vertexPartition_cubic]
      exact (graftFiniteTree_retained_angles s x t y c).symm
    | inr a =>
      obtain ⟨i,v⟩ := a
      change forestVertexAngles d (forestHalfVertexEquiv d (forestSlotHalfIndex d (.inr i) v)) =
        vertexAngles (.inl (forestDownTree d)) (vertexIndexEquiv (forestDownTree d)
          (.inr (E.symm (.inr ⟨i,v⟩))))
      rw [forestHalfVertexEquiv_slot,forestSlotAngles]
      exact (graftFiniteTree_child_angles s x t y i v).symm

def fullForestHalfIndex (d : FiniteForestSeed) (v : Vertex (.inl (fullForestTree d))) :
    ForestHalfIndex d :=
  (swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1).symm
    ((vertexIndexEquiv (fullForestTree d)).symm v)

def fullForestRotated (d : FiniteForestSeed) (v : Vertex (.inl (fullForestTree d))) : Bool :=
  swingGraftRotation (forestUpTree d).1 (forestDownTree d).1 (fullForestHalfIndex d v)

def fullForestRotation (d : FiniteForestSeed) (v : Vertex (.inl (fullForestTree d))) : Fin 3 :=
  if fullForestRotated d v then 2 else 0

private theorem swingSourcePort_inverse (d : FiniteForestSeed)
    (v : Vertex (.inl (fullForestTree d))) (j : Fin 3) :
    gluedSourcePort (forestUpTree d).1 (forestDownTree d).1 (fullForestHalfIndex d v)
      (turnSide (fullForestRotation d v) j) = j := by
  rw [swingGraftRotation_port]
  unfold fullForestRotation fullForestRotated
  split
  · fin_cases j <;> decide
  · rfl

theorem fullForestPairing (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (v w : Vertex (.inl (fullForestTree d))) (j k : Fin 3) :
    Paired (.inl (fullForestTree d)) v j w k ↔ forestPaired d (fullForestVertexEquiv d v)
      (turnSide (fullForestRotation d v) j) (fullForestVertexEquiv d w)
      (turnSide (fullForestRotation d w) k) := by
  let T := fullForestTree d
  let s := (forestUpTree d).1
  let a := (forestDownTree d).1
  let v' := fullForestHalfIndex d v
  let w' := fullForestHalfIndex d w
  let j' := turnSide (fullForestRotation d v) j
  let k' := turnSide (fullForestRotation d w) k
  have h1 : vertexIndexEquiv T (swingNodeEquiv s a v') = v := by
    dsimp only [v',fullForestHalfIndex]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have h2 : vertexIndexEquiv T (swingNodeEquiv s a w') = w := by
    dsimp only [w',fullForestHalfIndex]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have h := ((actual_Paired_indexed T _ _ _ _).trans (swingNode_indexedPaired s a v' j' w' k')).trans
    ((gluedPaired_iff_explicitForestPaired d v' w' j' k').trans
      (explicitForestPaired_iff d h _ _ _ _))
  rw [h1,h2] at h
  have hj : gluedSourcePort s a v' j' = j := swingSourcePort_inverse d v j
  have hk : gluedSourcePort s a w' k' = k := swingSourcePort_inverse d w k
  rw [hj,hk] at h
  exact h

theorem fullForestAngles (d : FiniteForestSeed) (v : Vertex (.inl (fullForestTree d))) :
    vertexAngles (.inl (fullForestTree d)) v =
      (forestVertexAngles d (fullForestVertexEquiv d v)).map
        (if fullForestRotated d v then rotateAngles else id) := by
  let z := fullForestHalfIndex d v
  have hV : vertexIndexEquiv (fullForestTree d)
      (swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1 z) = v := by
    dsimp only [z,fullForestHalfIndex]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have h := swingFiniteTree_angles (forestUpTree d) (forestDownTree d) z
  change vertexAngles (.inl (fullForestTree d))
      (vertexIndexEquiv (fullForestTree d) (swingNodeEquiv _ _ z)) =
      Option.map _ (Sum.elim _ _ z) at h
  rw [hV,← forestHalfVertexAngles d z] at h
  exact h

theorem fullForestLeaf (d : FiniteForestSeed) (v : Vertex (.inl (fullForestTree d))) :
    IsLeaf (.inl (fullForestTree d)) v ↔ forestLeaf d (fullForestVertexEquiv d v) := by
  have hLeaf (a : GraftVertex (finiteGraftedData d)) : forestLeaf d a ↔ forestVertexAngles d a = none := by
    cases a <;> rfl
  rw [IsLeaf,fullForestAngles,hLeaf]
  cases forestVertexAngles d (fullForestVertexEquiv d v) <;> simp

theorem fullForestCommonGauge (d : FiniteForestSeed) (hc : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    ∃ s : ℝ, 0 < s ∧ ∀ (v : Vertex (.inl (fullForestTree d))) (j : Fin 3),
      forestLambda d (fullForestVertexEquiv d v) (turnSide (fullForestRotation d v) j) =
        s * vertexLambdas (.inl (fullForestTree d)) v j := by
  let T := fullForestTree d
  let E := fullForestVertexEquiv d
  let L (v : Vertex (.inl T)) (j : Fin 3) :=
    forestLambda d (E v) (turnSide (fullForestRotation d v) j)
  have hT : ValidCode (.inl T) := fullForestTree_strict d hc hChild
  have hp : ValidCode (patchCode (finiteGraftedData d)) := strict_free _ _ _ hc.1
  have hb (p : BlackPort d.1) : ValidCode (.inl (d.2.2 p)) := strict_free _ _ _ (hChild p)
  have hLocal (v : Vertex (.inl T)) (c : Code) (u : Vertex c) (a : ℝ) (ha : 0 < a)
      (hC : ValidCode c) (hA : vertexAngles c u = forestVertexAngles d (E v))
      (hL : ∀ j, forestLambda d (E v) j = a * vertexLambdas c u j) :
      ∃ b : ℝ, 0 < b ∧ ∀ j, L v j = b * vertexLambdas (.inl T) v j := by
    have hAngles := fullForestAngles d v
    change vertexAngles (.inl T) v =
      (forestVertexAngles d (E v)).map _ at hAngles
    rw [← hA] at hAngles
    have hSel (j : Fin 3) :
        (if fullForestRotated d v then (finRotate 3).symm (turnSide (fullForestRotation d v) j)
          else turnSide (fullForestRotation d v) j) = j := by
      have h := swingSourcePort_inverse d v j
      rwa [swingGraftRotation_port] at h
    suffices hRatio : ∃ b : ℝ, 0 < b ∧ ∀ j,
        vertexLambdas c u j = b * vertexLambdas (.inl T) v
          (if fullForestRotated d v then (finRotate 3).symm j else j) by
      obtain ⟨b,hb,hb⟩ := hRatio
      refine ⟨a*b,mul_pos ha ‹0 < b›,fun j => ?_⟩
      dsimp only [L]
      rw [hL,hb,hSel,mul_assoc]
    cases hr : fullForestRotated d v
    · apply lambda_ratio_of_equal_angles u v
      rw [hAngles,hr]
      cases vertexAngles c u <;> rfl
    · cases hu : vertexAngles c u with
      | none =>
        have hv : vertexAngles (.inl T) v = none := by rw [hAngles,hu]; rfl
        obtain ⟨b,hb,hb'⟩ := lambda_ratio_of_equal_angles u v (hu.trans hv.symm)
        exact ⟨b,hb,fun j => by
          rw [hb' j]
          simp only [vertexLambdas,hv]⟩
      | some ab =>
        have hv : vertexAngles (.inl T) v = some (rotateAngles ab) := by
          rw [hAngles,hu,hr]
          rfl
        have hab : ab ∈ positiveAngleTriangle := vertexAngles_positive c hC u ab hu
        simpa only [ite_true] using lambda_ratio_of_rotated_angles hC u v ab hab hu hv
  apply exists_common_lambda_gauge (.inl T) hT L
  · intro v
    cases he : E v with
    | inl i =>
      exact hLocal v (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) 1
        zero_lt_one hp (by rw [he]; rfl) (fun j => by rw [he,one_mul]; rfl)
    | inr z =>
      obtain ⟨p,u⟩ := z
      exact hLocal v (.inl (d.2.2 p)) u.val
        (incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) p))
        (Real.exp_pos _) (hb p) (by rw [he]; rfl) (fun j => by rw [he]; rfl)
  · intro v w j k h
    exact forestPaired_lambda_eq d hc hChild _ _ _ _
      ((fullForestPairing d hc v w j k).mp h)

end WP.V5.Brownian.BC.FiniteForestCoding
