import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedParameter

/-! The actual deck action and covering of the ordinary locus in the calibrated disk. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

def MarkedFlow.deck (a : W₄) (z : ℂ) : ℂ :=
  diskRead flow.b.toSL2R⁻¹ (flow.r.val.hom a • diskLift flow.b.toSL2R z)

def MarkedFlow.projection (z : ℂ) : Surface h₄ (Y₀ x) :=
  flow.anchor (π₀ (flow.F.symm (diskLift flow.b.toSL2R z)))

theorem MarkedFlow.deck_mem (a : W₄) (z : ℂ) : flow.deck a z ∈ 𝔻₀ :=
  diskRead_mem _ _

theorem MarkedFlow.lift_deck (a : W₄) (z : ℂ) :
    diskLift flow.b.toSL2R (flow.deck a z) = flow.r.val.hom a • diskLift flow.b.toSL2R z := by
  unfold MarkedFlow.deck
  simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹
    (flow.r.val.hom a • diskLift flow.b.toSL2R z)

theorem MarkedFlow.deck_one {z : ℂ} (hz : z ∈ 𝔻₀) : flow.deck 1 z = z := by
  rw [MarkedFlow.deck, map_one, one_smul, diskRead_lift _ hz]

theorem MarkedFlow.deck_mul (a b : W₄) (z : ℂ) :
    flow.deck (a * b) z = flow.deck a (flow.deck b z) := by
  rw [MarkedFlow.deck, map_mul, mul_smul, ← flow.lift_deck]
  rfl

theorem MarkedFlow.reference_deck (a : W₄) (z : ℂ) :
    flow.F.symm (diskLift flow.b.toSL2R (flow.deck a z)) =
      (a : PSL2) • flow.F.symm (diskLift flow.b.toSL2R z) := by
  apply flow.F.injective
  rw [flow.F.apply_symm_apply, flow.lift_deck, flow.base, flow.F.apply_symm_apply]

theorem MarkedFlow.affine_projection (z : ℂ) :
    loc h₄ (Y₀ x) false (flow.affineDisk z) = flow.projection z :=
  flow.affine_point z

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
