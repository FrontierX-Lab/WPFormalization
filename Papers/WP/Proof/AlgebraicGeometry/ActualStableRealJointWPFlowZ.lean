import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowLocalZ
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowReadings

/-! The global current on the marked disk, with its affine deck jump. -/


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

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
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

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)

theorem MarkedFlow.localZ_eq (v : V) (hw : w ∈ 𝔻₀)
    (hr : flow.Reads w z B t a) (hs : flow.Reads w z' B' t' a') :
    flow.localZ a' v z' = flow.localZ a v z := by
  have hs' : flow.Reads (flow.deck 1 w) z' B' t' a' := by rw [flow.deck_one hw]; exact hs
  have he := flow.localZ_deck v 1 hr hs'
  have ht := velocity_cocycle flow.regular v 1 1
  rw [one_mul, map_one, act_one] at ht
  have h₁ : velocity flow.regular v 1 = 0 := add_right_cancel (ht.symm.trans (zero_add _).symm)
  rw [h₁, map_one, act_one, zero_add] at he
  exact he

def MarkedFlow.Z (hc : MarkedFlow.Control h i flow) (v : V) (w : ℂ) : Mat := by
  classical
  exact if hw : w ∈ 𝔻₀ then
    let q := flow.readings hc hw
    flow.localZ q.choose_spec.choose_spec.choose_spec.choose v q.choose else 0

theorem MarkedFlow.Z_at (hc : MarkedFlow.Control h i flow) (v : V)
    (hr : flow.Reads w z B t a) : flow.Z hc v w = flow.localZ a v z := by
  have hw : w ∈ 𝔻₀ := hr.1.1 ▸ hr.1.2.self_of_nhds.2.2.1
  rw [Z, dite_eq_left hw]
  exact flow.localZ_eq v hw hr (flow.readings hc hw).choose_spec.choose_spec.choose_spec.choose_spec

theorem MarkedFlow.Z_deck (hc : MarkedFlow.Control h i flow) (v : V) (d : Wₙ)
    {z : ℂ} (hz : z ∈ 𝔻₀) :
    flow.Z hc v (flow.deck d z) =
      velocity flow.regular v d + act ((flow.f x).val.hom d) (flow.Z hc v z) := by
  obtain ⟨_, _, _, _, hr⟩ := flow.readings hc hz
  obtain ⟨_, _, _, _, hs⟩ := flow.readings hc (flow.deck_mem d z)
  rw [flow.Z_at hc v hr, flow.Z_at hc v hs]
  exact flow.localZ_deck v d hr hs

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
