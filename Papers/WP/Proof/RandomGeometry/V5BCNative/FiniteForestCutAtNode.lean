import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.FreeIff
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCoordinates.TurnBranch
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.GluedGraph

/-! Exact original angle splitting along the path to any actual edge.
The two halves use the original incoming conventions and the angular
map is the composition of the original cyclic changes of charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

private def turnBranchRight (l r a : Shape) :
    (Coordinates (.node () l r) × Coordinates a) ≃ᵐ
      Coordinates r × Coordinates (.node () a l) :=
  (turnBranch l r a).trans (MeasurableEquiv.prodComm.trans (turnBranch r a l))

private theorem turnBranchRight_measurePreserving (l r a : Shape) :
    MeasurePreserving (turnBranchRight l r a) :=
  (turnBranch_measurePreserving r a l).comp
    (Measure.measurePreserving_swap.comp (turnBranch_measurePreserving l r a))

/-- The two original halves at the incoming edge of an actual indexed
vertex. The first half is below it and the second faces toward the old
leaf root. -/
def nodeCutShapes : (s a : Shape) → NodeIndex s → Shape × Shape
  | .nil,a,_ => (.nil,a)
  | .node () l r,a,.inl _ => (.node () l r,a)
  | .node () l r,a,.inr (.inl v) => nodeCutShapes l (.node () r a) v
  | .node () l r,a,.inr (.inr v) => nodeCutShapes r (.node () a l) v

def nodeCutCoordinates : (s a : Shape) → (v : NodeIndex s) →
    Coordinates s × Coordinates a ≃ᵐ
      Coordinates (nodeCutShapes s a v).1 × Coordinates (nodeCutShapes s a v).2
  | .nil,_,_ => MeasurableEquiv.refl _
  | .node () _ _,_,.inl _ => MeasurableEquiv.refl _
  | .node () l r,a,.inr (.inl v) => (turnBranch l r a).trans (nodeCutCoordinates l (.node () r a) v)
  | .node () l r,a,.inr (.inr v) =>
      (turnBranchRight l r a).trans (nodeCutCoordinates r (.node () a l) v)

theorem nodeCutCoordinates_measurePreserving (s a : Shape) (v : NodeIndex s) :
    MeasurePreserving (nodeCutCoordinates s a v) := by
  induction s generalizing a with
  | nil => exact MeasurePreserving.id _
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · exact MeasurePreserving.id _
    · exact (hl (.node () r a) v).comp (turnBranch_measurePreserving l r a)
    · exact (hr (.node () a l) v).comp (turnBranchRight_measurePreserving l r a)

def joinedStrictAngles (s a : Shape) (z : Coordinates s × Coordinates a) : Prop :=
  StrictAdmissible 0 s z.1 ∧ StrictAdmissible 0 a z.2 ∧
    rootOpposite s z.1 + rootOpposite a z.2 < Real.pi

private theorem turnBranch_joinedStrictAngles (l r a : Shape)
    (z : Coordinates (.node () l r) × Coordinates a) :
    joinedStrictAngles l (.node () r a) (turnBranch l r a z) ↔
      joinedStrictAngles (.node () l r) a z := by
  obtain ⟨x,y⟩ := z
  have h := turnBranch_glued_free_iff l r a x y
  unfold joinedStrictAngles
  rw [turnBranch_apply]
  exact h

private theorem joinedStrictAngles_swap (s a : Shape) (z : Coordinates s × Coordinates a) :
    joinedStrictAngles a s z.swap ↔ joinedStrictAngles s a z := by
  simp only [joinedStrictAngles,Prod.fst_swap,Prod.snd_swap,add_comm,and_left_comm]

private theorem turnBranchRight_joinedStrictAngles (l r a : Shape)
    (z : Coordinates (.node () l r) × Coordinates a) :
    joinedStrictAngles r (.node () a l) (turnBranchRight l r a z) ↔
      joinedStrictAngles (.node () l r) a z :=
  (turnBranch_joinedStrictAngles r a l (turnBranch l r a z).swap).trans
    ((joinedStrictAngles_swap l (.node () r a) (turnBranch l r a z)).trans
      (turnBranch_joinedStrictAngles l r a z))

/-- Splitting at any actual edge preserves exactly the original two strict
half conditions and their joined angle constraint. -/
theorem nodeCutCoordinates_joinedStrictAngles (s a : Shape) (v : NodeIndex s)
    (z : Coordinates s × Coordinates a) :
    joinedStrictAngles (nodeCutShapes s a v).1 (nodeCutShapes s a v).2
      (nodeCutCoordinates s a v z) ↔ joinedStrictAngles s a z := by
  induction s generalizing a with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · rfl
    · exact (hl (.node () r a) v (turnBranch l r a z)).trans (turnBranch_joinedStrictAngles l r a z)
    · exact (hr (.node () a l) v (turnBranchRight l r a z)).trans
        (turnBranchRight_joinedStrictAngles l r a z)

private theorem turnBranchRight_active (l r a : Shape)
    (x : Coordinates (.node () l r)) (y : Coordinates a) :
    (turnBranchRight l r a (x,y)).1 = rightCoordinates l r x := by
  unfold turnBranchRight
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,turnBranch_apply]
  change (turnBranch r a l
    ((WP.V5.BC.splitBranch r a).symm
      (rotateAngles (firstAngles l r x),rightCoordinates l r x,y),
       leftCoordinates l r x)).1 = _
  rw [turnBranch_apply,packed_left]

/-- The first split half is literally the original downward subtree at
the selected valid node address. -/
theorem nodeCutCoordinates_decode_lower (s a : Shape) (v : NodeIndex s)
    (z : Coordinates s × Coordinates a) :
    treeAfter (decode s z.1) (nodeAddress s v) =
      some (decode (nodeCutShapes s a v).1 (nodeCutCoordinates s a v z).1) := by
  induction s generalizing a with
  | nil => cases v; rfl
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · rfl
    · have h := hl (.node () r a) v (turnBranch l r a z)
      cases z with
      | mk x y =>
        rw [turnBranch_apply] at h
        exact h
    · have h := hr (.node () a l) v (turnBranchRight l r a z)
      cases z with
      | mk x y =>
        rw [turnBranchRight_active] at h
        exact h

private def turnNodeRight (l r a : Shape) :
    NodeIndex (.node () l r) ⊕ NodeIndex a ≃ NodeIndex r ⊕ NodeIndex (.node () a l) :=
  (turnNode l r a).trans ((Equiv.sumComm _ _).trans (turnNode r a l))

private def turnNodeRightPort (l r a : Shape) (x : NodeIndex (.node () l r) ⊕ NodeIndex a) :
    Equiv.Perm (Fin 3) :=
  (turnNodePort l r a x).trans
    (turnNodePort r a l ((Equiv.sumComm _ _) (turnNode l r a x)))

private theorem gluedPaired_swap (s a : Shape) (x y : NodeIndex s ⊕ NodeIndex a) (j k : Fin 3) :
    gluedPaired a s ((Equiv.sumComm _ _) x) j ((Equiv.sumComm _ _) y) k ↔
      gluedPaired s a x j y k := by
  rcases x with x | x <;> rcases y with y | y <;> rfl

private theorem turnNodeRight_gluedPaired (l r a : Shape)
    (x y : NodeIndex (.node () l r) ⊕ NodeIndex a) (j k : Fin 3) :
    gluedPaired r (.node () a l) (turnNodeRight l r a x) (turnNodeRightPort l r a x j)
      (turnNodeRight l r a y) (turnNodeRightPort l r a y k) ↔
      gluedPaired (.node () l r) a x j y k :=
  (turnNode_gluedPaired r a l _ _ _ _).trans
    ((gluedPaired_swap l (.node () r a) _ _ _ _).trans
      (turnNode_gluedPaired l r a x j y k))

/-- Every original vertex survives the exact split, in one of its two
original halves. -/
def nodeCutVertexEquiv : (s a : Shape) → (v : NodeIndex s) →
    NodeIndex s ⊕ NodeIndex a ≃
      NodeIndex (nodeCutShapes s a v).1 ⊕ NodeIndex (nodeCutShapes s a v).2
  | .nil,_,_ => Equiv.refl _
  | .node () _ _,_,.inl _ => Equiv.refl _
  | .node () l r,a,.inr (.inl v) => (turnNode l r a).trans (nodeCutVertexEquiv l (.node () r a) v)
  | .node () l r,a,.inr (.inr v) =>
      (turnNodeRight l r a).trans (nodeCutVertexEquiv r (.node () a l) v)

def nodeCutPortEquiv : (s a : Shape) → NodeIndex s → (NodeIndex s ⊕ NodeIndex a) →
    Equiv.Perm (Fin 3)
  | .nil,_,_,_ => Equiv.refl _
  | .node () _ _,_,.inl _,_ => Equiv.refl _
  | .node () l r,a,.inr (.inl v),x =>
      (turnNodePort l r a x).trans (nodeCutPortEquiv l (.node () r a) v (turnNode l r a x))
  | .node () l r,a,.inr (.inr v),x =>
      (turnNodeRightPort l r a x).trans
        (nodeCutPortEquiv r (.node () a l) v (turnNodeRight l r a x))

/-- The canonical split at an actual edge retains both directions of
every original side pairing, including the edge at the split. -/
theorem nodeCutVertexEquiv_gluedPaired (s a : Shape) (v : NodeIndex s)
    (x y : NodeIndex s ⊕ NodeIndex a) (j k : Fin 3) :
    gluedPaired (nodeCutShapes s a v).1 (nodeCutShapes s a v).2
      (nodeCutVertexEquiv s a v x) (nodeCutPortEquiv s a v x j)
      (nodeCutVertexEquiv s a v y) (nodeCutPortEquiv s a v y k) ↔
      gluedPaired s a x j y k := by
  induction s generalizing a j k with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · rfl
    · exact (hl (.node () r a) v _ _ _ _).trans (turnNode_gluedPaired l r a x j y k)
    · exact (hr (.node () a l) v _ _ _ _).trans (turnNodeRight_gluedPaired l r a x y j k)

end WP.V5.Brownian.BC.FiniteForestCoding
