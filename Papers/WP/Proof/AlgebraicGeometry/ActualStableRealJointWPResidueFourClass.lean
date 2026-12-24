import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueActualPeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueGeneratorSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceCuff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFour

/-! The actual four-point Weil–Petersson cuff class, including the compactifying boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Forget Forget.Descent Pieces Pieces.Moving
open Collision.FibrePatch Forget.Fibre.System
open Drop Physical.Liouville Physical.Boundary
variable (μ : SourceMetric h₄) {W : NormalWindows (frames h₄)} (hW : AdaptedWindows W)
local notation "v₄" => interiorValue μ fourMetric hW

theorem four_levi_cuff (j : Index (families h₄)) (y : V) (hy : y ∈ smoothOpen h₄ j) :
    leviCoefficient (v₄ j) y = -intrinsic j y ![e₄, r₄] := by
  let _ := hy.2
  obtain ⟨a,h⟩ := controlled_flow j y hy
  obtain ⟨S,q,hq,he⟩ := a.levi_generator_sum μ hW hy
  rw [actual_native_trace a hy.1 S h hq,neg_add_cancel] at he
  exact eq_neg_of_add_eq_zero_left he

theorem four_actual_class : HasCuffClass h₄ (cohomologyData 0 4) := by
  obtain ⟨ν,hn⟩ := Extension.thick_metric h₄
  obtain ⟨A,ha⟩ := adapted_windows (frames h₄) h₄
  exact reflected_class_of_levi ν ha (Extension.flat_nodes h₄ hn)
    (four_levi_cuff ν ha) (four_bounded ν ha hn)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
