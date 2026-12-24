import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreInward
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPantsPeripheral

/-! The inward word reads the physical left or right half of the marked cuff. -/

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
open WP.Geometry.HyperbolicModel.Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicBoundary
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



theorem inward_side {Γ : SurfaceGroup} {a : PSLAxis Γ} (S : CutSides a)
    {C : CutComponent a} {x : ℍ} (hc : C = S.left ∨ C = S.right)
    (hx : x ∈ componentRegion a C) (t : Bool)
    (h : Inward (if t then (a.deck : PSL2)⁻¹ else (a.deck : PSL2)) x) :
    C = if t then S.left else S.right := by
  cases t with
  | false =>
    apply hc.resolve_left
    intro he
    rw [he] at hx
    obtain ⟨z,hz,rfl⟩ := S.leftSide hx
    apply Inward.not_inverse (x := (a.deck : PSL2)) h
    refine inward_signed a.period_pos (shore_frame S) true ?_
    rw [inv_smul_smul]
    exact hz
  | true =>
    apply hc.resolve_right
    intro he
    rw [he] at hx
    obtain ⟨z,hz,rfl⟩ := S.rightSide hx
    have ht : Inward (a.deck : PSL2) (S.normalization • z) := by
      refine inward_signed a.period_pos (shore_frame S) false ?_
      rw [inv_smul_smul]
      exact hz
    exact ht.not_inverse h

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
