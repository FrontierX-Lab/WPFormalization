import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack

/-! Downward component pruning at the literal half-angle cut test. A black
frontier retains the COMPLETE original descendant, so reconstruction is fixed
substitution, not an arbitrary tree/geometry decoder. The implicit incoming
root leaf and arbitrary-component rerooting remain separate obligations. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentPruning
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

inductive CroppedTree where
  | redLeaf
  | blackLeaf (descendant : AngleTree)
  | cubic (angles : ℝ×ℝ) (left right : CroppedTree)

def restore : CroppedTree→AngleTree :=
  CroppedTree.rec .nil (fun t => t) (fun ab _ _ L R => .node ab L R)

def skeleton : CroppedTree→AngleTree :=
  CroppedTree.rec .nil (fun _ => .nil) (fun ab _ _ L R => .node ab L R)

def incomingNonobtuse : AngleTree→Prop :=
  BinaryTree.rec True (fun ab _ _ _ _ => Real.pi/2≤ab.1+ab.2)

def cutAt (a : ℝ) (t : AngleTree) : Prop := a≤Real.pi/2 ∧ incomingNonobtuse t

open _root_.Classical in
def crop : AngleTree→CroppedTree :=
  BinaryTree.rec .redLeaf (fun ab l r L R => .cubic ab
    (if cutAt ab.1 l then .blackLeaf l else L)
    (if cutAt ab.2 r then .blackLeaf r else R))

theorem restore_crop (t : AngleTree) : restore (crop t)=t := by
  classical
  induction t with
  | nil => rfl
  | node ab l r hl hr =>
    change BinaryTree.node ab (restore (if cutAt ab.1 l then .blackLeaf l else crop l))
      (restore (if cutAt ab.2 r then .blackLeaf r else crop r))=BinaryTree.node ab l r
    have hL : restore (if cutAt ab.1 l then .blackLeaf l else crop l)=l := by
      by_cases hc : cutAt ab.1 l
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc]; exact hl
    have hR : restore (if cutAt ab.2 r then .blackLeaf r else crop r)=r := by
      by_cases hc : cutAt ab.2 r
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc]; exact hr
    exact congrArg₂ (BinaryTree.node ab) hL hR

def cropFiniteTree (t : FiniteTree) : CroppedTree := crop (decode t.1 t.2)

theorem restore_cropFiniteTree (t : FiniteTree) :
    packAngleTree (restore (cropFiniteTree t))=t := by
  rw [cropFiniteTree,restore_crop]
  exact pack_decode t.1 t.2

def retainedCubics : CroppedTree→ℕ :=
  CroppedTree.rec 0 (fun _ => 0) (fun _ _ _ L R => 1+L+R)
def retainedRedLeaves : CroppedTree→ℕ :=
  CroppedTree.rec 1 (fun _ => 0) (fun _ _ _ L R => L+R)
def cutLeafMass : CroppedTree→ℕ :=
  CroppedTree.rec 0 (fun t => t.numLeaves) (fun _ _ _ L R => L+R)
def cutCubicMass : CroppedTree→ℕ :=
  CroppedTree.rec 0 (fun t => t.numNodes) (fun _ _ _ L R => L+R)

theorem restore_leaf_count (c : CroppedTree) :
    retainedRedLeaves c+cutLeafMass c=(restore c).numLeaves := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => simp only [retainedRedLeaves,cutLeafMass,restore,zero_add]
  | cubic ab l r hl hr =>
    change (retainedRedLeaves l+retainedRedLeaves r)+(cutLeafMass l+cutLeafMass r)=
      (restore l).numLeaves+(restore r).numLeaves
    omega

theorem restore_cubic_count (c : CroppedTree) :
    retainedCubics c+cutCubicMass c=(restore c).numNodes := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => simp only [retainedCubics,cutCubicMass,restore,zero_add]
  | cubic ab l r hl hr =>
    change (1+retainedCubics l+retainedCubics r)+(cutCubicMass l+cutCubicMass r)=
      (restore l).numNodes+(restore r).numNodes+1
    omega

theorem crop_leaf_mass (t : AngleTree) : retainedRedLeaves (crop t)+cutLeafMass (crop t)=t.numLeaves := by
  simpa only [restore_crop] using restore_leaf_count (crop t)

theorem crop_cubic_mass (t : AngleTree) : retainedCubics (crop t)+cutCubicMass (crop t)=t.numNodes := by
  simpa only [restore_crop] using restore_cubic_count (crop t)

end WP.V5.Brownian.BC.ComponentPruning
