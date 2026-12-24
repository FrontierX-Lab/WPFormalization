import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTransfer

/-! A pointed transition between two ordinary moving charts. -/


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

theorem MarkedFlow.anchor_base (ha : flow.Anchor w z B t a) :
    B (a₀, z) = above₀ (flow.projection w) := by
  rw [← ha.2.self_of_nhds.2.2.2, ha.1, flow.central]

theorem MarkedFlow.transition (d : Wₙ) (ha : flow.Anchor w z B t a)
    (ha' : flow.Anchor (flow.deck d w) z' B' t' a') :
    ∃ ξ : Y × ℂ → ℂ, AnalyticAt ℂ ξ (a₀, z) ∧ ξ (a₀, z) = z' ∧
      deriv (fibreMap ξ (a₀, z)) z ≠ 0 ∧
      ∀ᶠ q in 𝓝 (a₀, z), B' (Many.leafMove ξ q) = B q := by
  have hm := ha.2.self_of_nhds.1
  have hm' := ha'.2.self_of_nhds.1
  have hb : B (a₀, z) = B' (a₀, z') := by
    rw [flow.anchor_base ha, flow.anchor_base ha', flow.deck_proj]
  obtain ⟨h₁, h₂, h₃⟩ := hm.transition hm' hb
  let ξ := Prod.snd ∘ (t' ∘ B)
  have hc : AnalyticAt ℂ ξ (a₀, z) := analyticAt_snd.comp h₁
  have hs : ∀ᶠ q in 𝓝 (a₀, z), B' (Many.leafMove ξ q) = B q := by
    filter_upwards [h₃] with q hq
    exact (congrArg B' (show Many.leafMove ξ q = (t' ∘ B) q from
      Prod.ext hq.2.symm rfl)).trans hq.1
  refine ⟨ξ, hc, congrArg Prod.snd h₂, ?_, hs⟩
  have ht : Tendsto (fun u => (a₀, u)) (𝓝 z) (𝓝 (a₀, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu : AnalyticAt ℂ (fibreMap ξ (a₀, z)) z :=
    hc.comp (analyticAt_const.prod analyticAt_id)
  apply Uniformization.deriv_ne_zero_of_injOn hu (ht.eventually (hs.and hm.2.1))
  intro u hu₀ u' hu' h'
  have hh : Many.leafMove ξ (a₀, u) = Many.leafMove ξ (a₀, u') := Prod.ext rfl h'
  have he := hu₀.1.symm.trans ((congrArg B' hh).trans hu'.1)
  exact congrArg Prod.snd (hu₀.2.symm.trans ((congrArg t he).trans hu'.2))

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
