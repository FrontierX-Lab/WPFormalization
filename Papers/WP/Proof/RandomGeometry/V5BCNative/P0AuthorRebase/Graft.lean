import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorRecipe
import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceTail.SourceKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftCoordinates

/-! Substitution at every original black port, with a whole trajectory at the selected one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

def graft (s : Shape) (x : Coordinates s) (f : LeafNodeIndex s → FiniteTree) : FiniteTree :=
  ⟨graftLeafShapes s (fun j => (f j).1),
    (splitGraftedLeaves s (fun j => (f j).1)).symm (x,fun j => (f j).2)⟩

def joinTrees (ab : ℝ × ℝ) (l r : FiniteTree) : FiniteTree :=
  ⟨.node () l.1 r.1,(WP.V5.BC.splitBranch l.1 r.1).symm (ab,l.2,r.2)⟩

theorem graft_nil (x : Coordinates .nil) (f : LeafNodeIndex .nil → FiniteTree) :
    graft .nil x f = f () := rfl

theorem graft_node (l r : Shape) (x : Coordinates (.node () l r))
    (f : LeafNodeIndex (.node () l r) → FiniteTree) :
    graft (.node () l r) x f = joinTrees (firstAngles l r x)
      (graft l (leftCoordinates l r x) (fun j => f (.inl j)))
      (graft r (rightCoordinates l r x) (fun j => f (.inr j))) := rfl

/-- The selected child's first step remains in the trajectory. At the selected
leaf the finite argument is unused, so all finite inputs may be sampled jointly. -/
def assemble : (s : Shape) → Coordinates s → LeafNodeIndex s →
    (LeafNodeIndex s → FiniteTree) → Trajectory → Trajectory
  | .nil, _, _, _, v => v
  | .node () l r, x, i, f, v =>
    Sum.elim (fun j =>
      consTrajectory (true,(firstAngles l r x).swap,
        graft r (rightCoordinates l r x) (fun k => f (.inr k)))
        (assemble l (leftCoordinates l r x) j (fun k => f (.inl k)) v))
      (fun j =>
      consTrajectory (false,firstAngles l r x,
        graft l (leftCoordinates l r x) (fun k => f (.inl k)))
        (assemble r (rightCoordinates l r x) j (fun k => f (.inr k)) v)) i

theorem assemble_nil (x : Coordinates .nil) (i : LeafNodeIndex .nil)
    (f : LeafNodeIndex .nil → FiniteTree) (v : Trajectory) : assemble .nil x i f v = v := rfl

theorem assemble_left (l r : Shape) (x : Coordinates (.node () l r)) (i : LeafNodeIndex l)
    (f : LeafNodeIndex (.node () l r) → FiniteTree) (v : Trajectory) :
    assemble (.node () l r) x (.inl i) f v =
      consTrajectory (true,(firstAngles l r x).swap,
        graft r (rightCoordinates l r x) (fun k => f (.inr k)))
        (assemble l (leftCoordinates l r x) i (fun k => f (.inl k)) v) := rfl

theorem assemble_right (l r : Shape) (x : Coordinates (.node () l r)) (i : LeafNodeIndex r)
    (f : LeafNodeIndex (.node () l r) → FiniteTree) (v : Trajectory) :
    assemble (.node () l r) x (.inr i) f v =
      consTrajectory (false,firstAngles l r x,
        graft l (leftCoordinates l r x) (fun k => f (.inl k)))
        (assemble r (rightCoordinates l r x) i (fun k => f (.inr k)) v) := rfl

end WP.V5.Brownian.BC.P0AuthorRebase
