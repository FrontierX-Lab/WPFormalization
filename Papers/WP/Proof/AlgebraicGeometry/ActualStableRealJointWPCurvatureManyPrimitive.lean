import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureManyOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueJumpSmooth

/-! Scalar primitives for every pair of marked deformation directions. -/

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

namespace Many

variable {n : ℕ} {hr : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hr
local notation "Pₙ" => actualWPPeripheral 0 n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension 0 n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville


open scoped Matrix.Norms.Elementwise
variable {u v : RealModel (WP.dimension 0 n)}


local notation "U₀" => velocity (MarkedFlow.regular flow) u
local notation "V₀" => velocity (MarkedFlow.regular flow) v
local notation "ρ₀" => MarkedFlow.f flow x
variable {z : Deck (Subtype.val (actualWPReference 0 n hr)) → ℝ} {Z K : ℂ → Mat}

theorem MarkedFlow.trace_scalar (hz : cup ρ₀ U₀ V₀ = diff z)
    (hs : ∀ p ∈ 𝔻₀, ContDiffAt ℝ ∞ K p)
    (hk : ∀ a p, p ∈ 𝔻₀ →
      K (flow.deck a p) = (V₀) a + act ((ρ₀).val.hom a) (K p)) :
    ∃ f : ℂ → ℝ, (∀ p ∈ 𝔻₀, ContDiffAt ℝ ∞ f p) ∧
      ∀ a p, p ∈ 𝔻₀ → f (flow.deck a p) = traceJump ρ₀ U₀ z a (K p) + f p := by
  apply flow.sheets.scalar (J := fun a p => traceJump ρ₀ U₀ z a (K p))
  · exact fun a p hp => traceJump_smooth (hs p hp) _ _ _ _
  intro a b p hp
  rw [traceJump_mul (velocity_cocycle flow.regular u) hz, hk b p hp]

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
