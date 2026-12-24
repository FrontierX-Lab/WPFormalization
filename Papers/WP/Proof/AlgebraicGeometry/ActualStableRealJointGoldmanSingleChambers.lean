import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNativeWaist

/-! The actual labelled chambers of every singleton pants cut in genus zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

open WP.V5.Local.MarkedReference

theorem single_chambers {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P 0) (i : Fin (WP.dimension 0 n)) :
    IsSeparatingCut (D.sides i) ∧ ∃ l r : ℕ, (l - 1) + (r - 1) = n ∧
      Nonempty (SingleChamber P (D.axis i) (D.sides i).left l) ∧
      Nonempty (SingleChamber P (D.axis i) (D.sides i).right r) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let a := D.axis i
  let p := fun _ : Fin 1 => a
  have hp : WP.V5.Local.CutTree.IsSimpleCut R.val p :=
    ⟨fun _ => D.simple i,fun j k hj => (hj (Subsingleton.elim j k)).elim⟩
  let κ := prescribedNativeTuple R.val l p
  let hκ := prescribedNativeTuple_simple_disjoint R.val l p hp
  let hf := actual_reference_native_finite_area R l
  obtain ⟨hc,u,hWall,hu⟩ := singleton_waist_alignment R.val l a
  exact Shore.both_physical R l κ hκ.1 hκ.2.1 hκ.2.2 hf P a (D.sides i)
    hc u hWall hu (actual_reference_geometricGenus R l hf P D)


end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
