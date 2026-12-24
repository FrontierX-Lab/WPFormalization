import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedNative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTrace

/-! Closed actual surface integral of the curvature trace. -/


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

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g : ℕ} {h : 2 < 2 * g + 0}
local notation "V" => RealModel (WP.dimension g 0)
local notation "Y" => Model (WP.dimension g 0)
local notation "c₀" => complexify (WP.dimension g 0)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g 0 h
local notation "Pₙ" => actualWPPeripheral g 0 h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g 0

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g 0)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g 0) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g 0) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g 0) × ℂ}
  {a : Model (WP.dimension g 0) × ℂ → ℂ}

variable {B' : Model (WP.dimension g 0) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g 0) × ℂ}
  {a' : Model (WP.dimension g 0) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g 0)

local notation "P₀" => actualWPPeripheral g 0 h
local notation "D₀" => actualWPPants g 0 h
local notation "Sys" => System (Drop.forget h) (Y₀ x)

theorem MarkedFlow.closed_native (hc : MarkedFlow.Control h i flow)
    (hx : a₀ ∈ (domains h i).coordinates.domain) (S : Sys)
    {j : Fin (WP.dimension g 0)} (A : Cut (D₀) j) (hp : ∀ b ∈ ends A, Peripheral (P₀) b)
    (he : ends A = []) (u v : V) :
    Drop.Genus.nativeTrace hx S (c₀ u) (c₀ v) = -surfaceFunctional flow.regular A hp v u := by
  apply Shore.native_surface flow u v (flow.Z hc u) (flow.Z hc v)
    (flow.Z_smooth hc u) (flow.Z_smooth hc v)
    (fun d _ hz => flow.Z_deck hc u d hz) (fun d _ hz => flow.Z_deck hc v d hz) hx S _ A hp he
  intro k z hz
  obtain ⟨b,hb,hm,hu,ht⟩ := flow.lift_trace S k hc hz (fun l => Fin.elim0 l)
  exact ⟨b,⟨hb,hm,hu⟩,ht u v⟩

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
