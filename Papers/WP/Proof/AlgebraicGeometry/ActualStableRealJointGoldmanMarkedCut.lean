import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreAlign

/-! The actual labelled Goldman cut at every pants axis, for every stable type. -/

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


theorem marked_cut {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) (j : Fin (WP.dimension g n))
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) :
    ∃ A : Cut D j, (∀ v ∈ ends A, ForwardEnd P v) ∧ (ends A).length = n := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let a := D.axis j
  let p := fun _ : Fin 1 => a
  have hp : WP.V5.Local.CutTree.IsSimpleCut R.val p :=
    ⟨fun _ => D.simple j,fun i k hi => (hi (Subsingleton.elim i k)).elim⟩
  let κ := prescribedNativeTuple R.val l p
  let hκ := prescribedNativeTuple_simple_disjoint R.val l p hp
  let hf := actual_reference_native_finite_area R l
  obtain ⟨hc,u,hWall,hu⟩ := singleton_waist_alignment R.val l a
  exact Shore.align_both R l κ hκ.1 hκ.2.1 hκ.2.2 hf P D j hP hc u hWall hu


end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
