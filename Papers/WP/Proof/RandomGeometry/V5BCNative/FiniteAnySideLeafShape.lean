import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPhysicalLeafSlots

/-! The original physical leaf slot depends solely on the actual patch
shape and the original component shapes on its two sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

/-- The boundary slot of the original physical root, computed only from
the patch shape and the full graft shapes on either side. -/
def forestShapeBoundarySlot (s up : Shape) (down : LeafNodeIndex s → Shape)
    (k : Fin ((swingLeft up (graftLeafShapes s down)).numLeaves + 1)) : LeafIndex s :=
  let S := swingLeft up (graftLeafShapes s down)
  let v := vertexPartitionEquiv S (.inr ((leafOrder S).symm k))
  match (swingNodeEquiv up (graftLeafShapes s down)).symm v with
  | .inl _ => .inl ()
  | .inr v =>
    match graftNodeIndexEquiv s down v with
    | .inl _ => .inl ()
    | .inr a => .inr a.1

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 550000 in
-- Read the same selected leaf through the assembled shape's two dependent halves.
theorem forestPhysicalLeafSlot_shape_only (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    forestPhysicalLeafSlotFromShape d k =
      forestShapeBoundarySlot d.1.shape (forestUpTree d).1
        (fun j => (forestDownTrees d j).1) k := by
  let p := d.1
  let f (j : LeafNodeIndex p.shape) := (forestDownTrees d j).1
  let U := (forestUpTree d).1
  let D := graftLeafShapes p.shape f
  let S := swingLeft U D
  let E := graftNodeIndexEquiv p.shape f
  unfold forestPhysicalLeafSlotFromShape forestShapeBoundarySlot
  simp only [fullForestTree,swingFiniteTree,forestDownTree,graftFiniteTree]
  generalize (swingNodeEquiv U D).symm
    (vertexPartitionEquiv S (.inr ((leafOrder S).symm k))) = w
  cases w with
  | inl w => rfl
  | inr w =>
    obtain ⟨u,rfl⟩ := E.symm.surjective w
    dsimp only [E]
    rw [Equiv.apply_symm_apply]
    let read : ForestGraftTag d → LeafIndex p.shape :=
      fun t => match t with | .inl _ => .inl () | .inr a => a.1
    cases u with
    | inl u => exact congrArg read (forestRootTagEquiv_cubic d u)
    | inr u =>
      obtain ⟨i,z⟩ := u
      exact congrArg read (forestRootTagEquiv_child d i z)

end WP.V5.Brownian.BC.FiniteForestCoding
