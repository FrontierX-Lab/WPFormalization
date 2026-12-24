import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreStabilizer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndAssembly

/-! The native oriented generator projects to positive axial length. -/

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
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



theorem native_frame (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [IsCancelSMul l.group ℍ] (c : Classes.Primitive l.group) (v : l.group) :
    let H := actualCutLiftFrame l.group c v
    (π₀ H)⁻¹ * (l.equivalence (cutLiftGenerator l.group c v) : PSL2) * π₀ H =
      π₀ (Axial.diagonal (Classes.length l.group c)) := by
  intro H
  let u := Classes.representative l.group c
  let a := (deckEquiv l.group).symm u.deck
  have ha : u.deck = deckEquiv l.group a := ((deckEquiv l.group).apply_symm_apply _).symm
  have h := representedAxis_hyperbolic l.group u a ha
  let A := conjugator a h
  have hl : Classes.length l.group c = traceLength a :=
    (representedAxis_period_eq l.group u a ha).trans (translationLength_eq_traceLength a h)
  have hA : π₀ a = π₀ (A * Axial.diagonal (traceLength a) * A⁻¹) := by
    rcases conjugator_spec a h with he | he
    · exact congrArg π₀ he
    exact (congrArg π₀ he).trans (WP.V5.RootedHolonomy.PositiveFrame.project_neg _)
  rw [← l.projects]
  change (π₀ ((v : SL₂) * A))⁻¹ * π₀ ((v : SL₂) * a * (v : SL₂)⁻¹) * π₀ ((v : SL₂) * A) = _
  rw [hl,map_mul,map_mul,map_mul,map_inv,hA,map_mul,map_mul,map_inv]
  group

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
