import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.PackedCoordinates

/-! Literal inverse of the existing complete angle-tree decode. This keeps
all old shape coordinates and is not a geometric decoder or Source field. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentPruning
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

def packAngleTree : AngleTree→FiniteTree :=
  BinaryTree.rec ⟨.nil,fun i => Fin.elim0 i⟩
    (fun ab _ _ L R => ⟨.node () L.1 R.1,(WP.V5.BC.splitBranch L.1 R.1).symm (ab,L.2,R.2)⟩)

theorem decode_joinCell (ab : ℝ×ℝ) (L R : FiniteTree) :
    decode (.node () L.1 R.1) ((WP.V5.BC.splitBranch L.1 R.1).symm (ab,L.2,R.2))=
      BinaryTree.node ab (decode L.1 L.2) (decode R.1 R.2) := by
  change BinaryTree.node (firstAngles _ _ _) (decode _ (leftCoordinates _ _ _))
    (decode _ (rightCoordinates _ _ _))=_
  rw [packed_first,packed_left,packed_right]

theorem decode_pack (t : AngleTree) :
    decode (packAngleTree t).1 (packAngleTree t).2=t := by
  induction t with
  | nil => rfl
  | node ab l r hl hr =>
    exact (decode_joinCell ab (packAngleTree l) (packAngleTree r)).trans
      (congrArg₂ (BinaryTree.node ab) hl hr)

theorem pack_decode (s : Shape) : ∀ x : Coordinates s,
    packAngleTree (decode s x)=(⟨s,x⟩ : FiniteTree) := by
  induction s with
  | nil =>
    intro x
    change (⟨.nil,fun i => Fin.elim0 i⟩ : FiniteTree)=⟨.nil,x⟩
    exact congrArg (fun z : Coordinates .nil => (⟨.nil,z⟩ : FiniteTree)) (Subsingleton.elim _ _)
  | node u l r hl hr =>
    cases u
    intro x
    change (fun L R : FiniteTree => (⟨.node () L.1 R.1,
      (WP.V5.BC.splitBranch L.1 R.1).symm (firstAngles l r x,L.2,R.2)⟩ : FiniteTree))
      (packAngleTree (decode l (leftCoordinates l r x)))
      (packAngleTree (decode r (rightCoordinates l r x)))=_
    rw [hl,hr]
    change (⟨.node () l r,(WP.V5.BC.splitBranch l r).symm
      (firstAngles l r x,leftCoordinates l r x,rightCoordinates l r x)⟩ : FiniteTree)=⟨.node () l r,x⟩
    apply congrArg (fun z : Coordinates (.node () l r) => (⟨.node () l r,z⟩ : FiniteTree))
    exact (congrArg (WP.V5.BC.splitBranch l r).symm (WP.V5.BC.splitBranch_apply l r x)).symm.trans
      ((WP.V5.BC.splitBranch l r).symm_apply_apply x)

def angleTreeEquiv : AngleTree≃FiniteTree where
  toFun := packAngleTree
  invFun t := decode t.1 t.2
  left_inv := decode_pack
  right_inv t := pack_decode t.1 t.2

end WP.V5.Brownian.BC.ComponentPruning
