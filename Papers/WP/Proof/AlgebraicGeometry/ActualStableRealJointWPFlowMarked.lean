import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuiet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl

/-! An actual local motion of a marked curve in the given algebraic family. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)
local notation "A" y:max => above (hr := h) (j := i) (x := y)
def movingUpper (F : ℍ ≃ₜ ℍ) (b : ℍ) (U : V → ℍ ≃ₜ ℍ) (v : Y × ℂ) : ℂ :=
  U ((c₀).symm v.1) (F.symm (diskLift b.toSL2R v.2))

structure MarkedFlow (x : V) [Smooth (Y₀ x).prestable.projection] where
  anchor : Cₛ ≃ₜ Surface h (Y₀ x)
  F : ℍ ≃ₜ ℍ
  b : ℍ
  U : V → ℍ ≃ₜ ℍ
  f : V → Raw
  r : Raw
  valid : x ∈ smoothOpen h i
  S : System (Drop.forget h) (Y₀ x)
  G : Y → Surface h (Y₀ x) → Point X₀
  travel : Travels valid.1 S Finset.univ G
  quiet : Quiet S (anchor (π₀ (F.symm b)))
  source : BasedPlane h (Y₀ x) anchor F
  base : Equivariant h F r
  orientation : IsotopicToIdentity F
  regular : Holonomy.Regular f x
  disk : ∀ᶠ p in 𝓝 (c₀ x, (0 : ℂ)), RegularMap (movingUpper (g := g) (n := n) F b U) p
  equiv : ∀ᶠ y in 𝓝 x, Equivariant h (U y) (f y)
  target : ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y₀ y).prestable.projection)
    (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
    UniformizedBy h (Y₀ y) (f y) ∧ BasedPlane h (Y₀ y) (anchor.trans J) (U y) ∧
    ∀ u, (A(c₀ y)) (J u) = G (c₀ y) u

def MarkedFlow.Control {x : V} [Smooth (Y₀ x).prestable.projection] (flow : MarkedFlow h i x) :=
  ∀ y, flow.U y (flow.F.symm flow.b) = UpperHalfPlane.I

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
