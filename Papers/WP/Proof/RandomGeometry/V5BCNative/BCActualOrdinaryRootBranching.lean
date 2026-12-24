import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryWeightedGraft

/-! Summing the complete original graft pieces above one retained root
patch gives the ordinary critical distribution independently at each
actual black outgoing slot. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- Original black ports of one retained ordinary root patch. -/
abbrev OrdinaryRootBlackSlot (s : Shape) (red : Option (LeafNodeIndex s)) :=
  {j : LeafNodeIndex s // red ≠ some j}

local instance ordinaryRootBlackSlotFintype (s : Shape) (red : Option (LeafNodeIndex s)) :
    Fintype (OrdinaryRootBlackSlot s red) := Fintype.ofFinite _

/-- Retain each original selected black shape and use the actual trivial
red child at the forced red port. -/
def ordinaryGraftOfBlackShapes (s : Shape) (red : Option (LeafNodeIndex s))
    (shapes : OrdinaryRootBlackSlot s red → Shape) : OrdinaryFiniteGraftShape := by
  classical
  exact {
    skeleton := s
    red := red
    children := fun j => if hj : red ≠ some j then shapes ⟨j, hj⟩ else .nil
    redNil := fun j h => dite_eq_right (fun hj => hj h)
  }

@[simp]
theorem ordinaryGraftOfBlackShapes_children (s : Shape) (red : Option (LeafNodeIndex s))
    (shapes : OrdinaryRootBlackSlot s red → Shape) (j : OrdinaryRootBlackSlot s red) :
    (ordinaryGraftOfBlackShapes s red shapes).children j.val = shapes j := by
  classical
  change (if h : red ≠ some j.val then shapes ⟨j.val, h⟩ else BinaryTree.nil) = _
  rw [dite_eq_left j.property]

/-- Read the original weighted angle measure for each array of complete
child shapes and retain the actual root and all black children. -/
def ordinaryRootBlackShapeJoint (s : Shape) (red : Option (LeafNodeIndex s))
    (shapes : OrdinaryRootBlackSlot s red → Shape) :
    Measure (Coordinates s × (OrdinaryRootBlackSlot s red → FiniteTree)) :=
  let a := ordinaryGraftOfBlackShapes s red shapes
  let i : OrdinaryFiniteGraftIndex a.full := ⟨a, rfl⟩
  (ordinaryHalfShapeCoefficient a.full •
    (WP.V5.BC.angleVolume a.full).restrict (ordinaryFiniteGraftFibre a.full i)).map
    (Prod.map id (ordinaryGraftBlackForest a) ∘ splitOrdinaryFiniteGraft a.full i)

theorem ordinaryRootBlackShapeJoint_eq (s : Shape) (red : Option (LeafNodeIndex s))
    (shapes : OrdinaryRootBlackSlot s red → Shape) :
    ordinaryRootBlackShapeJoint s red shapes =
      (patchWeight ⟨s, red.map Sum.inr⟩ • patchCellMeasure ⟨s, red.map Sum.inr⟩).prod
        (Measure.pi fun j => ordinaryHalfShapeComponent (shapes j)) := by
  let a := ordinaryGraftOfBlackShapes s red shapes
  let i : OrdinaryFiniteGraftIndex a.full := ⟨a, rfl⟩
  let root := patchWeight ⟨s, red.map Sum.inr⟩ • patchCellMeasure ⟨s, red.map Sum.inr⟩
  have h := ordinaryWeightedGraftFibre_joint_blackForest a.full i
  have hKids :
      (fun j : OrdinaryBlackChild a => ordinaryHalfShapeComponent (a.children j.val)) =
        fun j : OrdinaryRootBlackSlot s red => ordinaryHalfShapeComponent (shapes j) := by
    funext j
    exact congrArg ordinaryHalfShapeComponent (ordinaryGraftOfBlackShapes_children s red shapes j)
  change ordinaryRootBlackShapeJoint s red shapes =
    root.prod (Measure.pi (fun j => ordinaryHalfShapeComponent (shapes j)))
  change ordinaryRootBlackShapeJoint s red shapes = _ at h
  rw [h]
  congr 1
  exact congrArg (fun m => Measure.pi m) hKids

/-- The full exact ordinary branching law above a genuine fixed root
patch. Each original black child is a complete independent critical
half-type tree, with its actual angle measure. -/
theorem ordinaryRootBranching_measure (s : Shape) (red : Option (LeafNodeIndex s)) :
    Measure.sum (ordinaryRootBlackShapeJoint s red) =
      (patchWeight ⟨s, red.map Sum.inr⟩ • patchCellMeasure ⟨s, red.map Sum.inr⟩).prod
        (Measure.pi fun _ : OrdinaryRootBlackSlot s red => criticalTreeMeasure (Real.pi / 2)) := by
  let J := OrdinaryRootBlackSlot s red
  let root := patchWeight ⟨s, red.map Sum.inr⟩ • patchCellMeasure ⟨s, red.map Sum.inr⟩
  have hFinite (shapes : J → Shape) (j : J) :
      IsFiniteMeasure (ordinaryHalfShapeComponent (shapes j)) :=
    ordinaryHalfShapeComponent_finite _
  have hSFinite (shapes : J → Shape) :
      SFinite (Measure.pi (fun j : J => ordinaryHalfShapeComponent (shapes j))) := inferInstance
  rw [ordinary_critical_half_forest_eq_shape_sum J]
  exact (congrArg Measure.sum (funext (ordinaryRootBlackShapeJoint_eq s red))).trans
    (Measure.prod_sum_right root _).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
