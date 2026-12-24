import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreStabilizer

/-! Distinct native chambers cannot be translated to one another. -/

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
namespace Shore



theorem not_translated (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F : Finset (Classes.Primitive l.group)) (v w : Components l.group F) (hvw : v ≠ w)
    (b : Deck Γ) :
    b • cutComponent l.group F (GlobalFactory.lift l.group F v) ≠
      cutComponent l.group F (GlobalFactory.lift l.group F w) := by
  intro h
  let z := GlobalFactory.lift l.group F v
  have hz := mem_cutComponent l.group F z (GlobalFactory.lift_mem l.group F v)
  have h' : (b : PSL2) • z ∈ cutComponent l.group F (GlobalFactory.lift l.group F w) := by
    rw [← h]
    exact ⟨z,hz,rfl⟩
  have he : OrbitSurface.projection l.group ((b : PSL2) • z) =
      OrbitSurface.projection l.group z := by
    have ha := lift_action Γ l (l.equivalence.symm b) z
    rw [l.equivalence.apply_symm_apply] at ha
    rw [ha]
    exact OrbitSurface.projection_smul l.group (l.equivalence.symm b) z
  exact Set.disjoint_left.mp (componentImages_disjoint l.group F hvw)
    (show OrbitSurface.projection l.group z ∈ componentImage l.group F v from ⟨z,hz,rfl⟩)
    ⟨_,h',he⟩

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
