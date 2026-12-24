import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicReroot.Shapes
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchCells
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Literal left-to-right boundary order, with incoming root port first.
The successor transports the optional red leaf and true black-port carrier.
Geometric incidence and angular-measure compatibility remain separate work. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def unitFinOne : Unit ≃ Fin 1 where
  toFun := fun _ => 0
  invFun := fun _ => ()
  left_inv := fun _ => rfl
  right_inv := fun _ => Subsingleton.elim _ _

/-- Actual recursive left-subtree-before-right-subtree leaf order. -/
def leafNodeOrder : (s : Shape) → LeafNodeIndex s ≃ Fin s.numLeaves :=
  BinaryTree.rec unitFinOne (fun _ _ _ L R =>
    (Equiv.sumCongr L R).trans finSumFinEquiv)

/-- Incoming leaf has rank zero; nonroot leaves follow in planar order. -/
def leafOrder (s : Shape) : LeafIndex s ≃ Fin (s.numLeaves+1) :=
  ((Equiv.sumCongr unitFinOne (leafNodeOrder s)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_comm 1 s.numLeaves))

theorem leafOrder_incoming (s : Shape) : (leafOrder s (Sum.inl ())).val = 0 := rfl

/-- Old rank1 becomes the new incoming rank0. This is the fixed cyclic
rank-shift candidate; no arbitrary enumeration/equivalence is chosen. -/
def successorLeafEquiv (s : Shape) : LeafIndex s ≃ LeafIndex (successorShape s) :=
  (((leafOrder s).trans (finRotate (s.numLeaves+1)).symm).trans
    (finCongr (congrArg (fun n => n+1) (successor_numLeaves s)).symm)).trans
      (leafOrder (successorShape s)).symm

def successorPatch (p : PatchShape) : PatchShape :=
  ⟨successorShape p.shape,p.redLeaf.map (successorLeafEquiv p.shape)⟩

def successorPatchEquiv : PatchShape ≃ PatchShape :=
  patchShapeEquiv.trans ((Equiv.sigmaCongr successorShapeEquiv
    (fun s => Equiv.optionCongr (successorLeafEquiv s))).trans patchShapeEquiv.symm)

theorem successorPatchEquiv_apply (p : PatchShape) : successorPatchEquiv p = successorPatch p := rfl

theorem successorPatch_redBit (p : PatchShape) : redBit (successorPatch p) = redBit p := by
  simp only [successorPatch,redBit,Option.isSome_map]

theorem successorPatch_totalDegree (p : PatchShape) :
    VertexRoot.totalDegree (successorPatch p) = VertexRoot.totalDegree p := by
  rw [VertexRoot.totalDegree,VertexRoot.totalDegree,leafIndex_card,leafIndex_card]
  exact congrArg (fun n => n+1) (successor_numLeaves p.shape)

theorem successorPatch_blackPorts (p : PatchShape) : blackPorts (successorPatch p) = blackPorts p := by
  have h0 := blackPorts_redBit p
  have h1 := blackPorts_redBit (successorPatch p)
  rw [successorPatch_redBit,successorPatch_totalDegree] at h1
  omega

theorem successorPatch_associatedCount (p : PatchShape) :
    associatedCount (successorPatch p) = associatedCount p := by
  rw [associatedCount_degree_formula,associatedCount_degree_formula,
    successorPatch_totalDegree,successorPatch_redBit]

theorem successorPatch_rootBias (p : PatchShape) : rootBias (successorPatch p) = rootBias p := by
  rw [rootBias,rootBias,successorPatch_associatedCount,successorPatch_totalDegree]

/-- Transport actual nonred boundary ports; no cardinality-only choice. -/
def successorBlackPortEquiv (p : PatchShape) : BlackPort p ≃ BlackPort (successorPatch p) where
  toFun i := ⟨successorLeafEquiv p.shape i.val,by
    intro h
    apply i.property
    apply (Equiv.optionCongr (successorLeafEquiv p.shape)).injective
    exact h⟩
  invFun j := ⟨(successorLeafEquiv p.shape).symm j.val,by
    intro h
    apply j.property
    change p.redLeaf.map (successorLeafEquiv p.shape) = some j.val
    rw [h,Option.map_some]
    exact congrArg (fun i : LeafIndex (successorShape p.shape) => some i)
      ((successorLeafEquiv p.shape).apply_symm_apply j.val)⟩
  left_inv i := by apply Subtype.ext; exact (successorLeafEquiv p.shape).symm_apply_apply i.val
  right_inv j := by apply Subtype.ext; exact (successorLeafEquiv p.shape).apply_symm_apply j.val

end WP.V5.Brownian.BC.CyclicReroot
