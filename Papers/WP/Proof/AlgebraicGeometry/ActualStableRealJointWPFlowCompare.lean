import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTransition

/-! Overlap of two lifts up to the prescribed deck transformation. -/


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

theorem MarkedFlow.anchor_compare (d : Wₙ) (ha : flow.Anchor w z B t a)
    (ha' : flow.Anchor (flow.deck d w) z' B' t' a') {ξ : Y × ℂ → ℂ}
    (hc : AnalyticAt ℂ ξ (a₀, z)) (hξ : ξ (a₀, z) = z')
    (hb : ∀ᶠ q in 𝓝 (a₀, z), B' (Many.leafMove ξ q) = B q) :
    ∀ᶠ q in 𝓝 (a₀, z), a' (Many.leafMove ξ q) = flow.deck d (a q) := by
  let R := Many.leafMove ξ
  have ht : AnalyticAt ℂ R (a₀, z) := analyticAt_fst.prod hc
  have he : R (a₀, z) = (a₀, z') := Prod.ext rfl hξ
  have ht' : Tendsto R (𝓝 (a₀, z)) (𝓝 (a₀, z')) := he ▸ ht.continuousAt
  obtain ⟨r, hr, hi⟩ := flow.projection_inj (flow.deck_mem d w)
  have hu : Tendsto a (𝓝 (a₀, z)) (𝓝 w) :=
    ha.1 ▸ ha.2.self_of_nhds.2.1.continuousAt
  have ht₁ : Tendsto (a' ∘ R) (𝓝 (a₀, z)) (𝓝 (flow.deck d w)) := by
    rw [← ha'.1]; exact ha'.2.self_of_nhds.2.1.continuousAt.tendsto.comp ht'
  have hh : ContinuousAt (flow.deck d) w :=
    (diskRead_smooth _ _).continuousAt.comp
      ((continuous_const_smul _).continuousAt.comp
        (diskLift_smooth _ (show w ∈ 𝔻₀ from ha.1 ▸ ha.2.self_of_nhds.2.2.1)).continuousAt)
  have ht₂ := hh.tendsto.comp hu
  filter_upwards [hb, ha.2, ht'.eventually ha'.2, ht₁.eventually (ball_mem_nhds _ hr),
    ht₂.eventually (ball_mem_nhds _ hr), continuousAt_fst.eventually
      (injective_near flow.valid.1 flow.S flow.G flow.travel)] with q hq hq₁ hq₂ hv hv' hi'
  apply hi hv hv'
  apply hi'
  simp only [Function.comp_apply, flow.deck_proj]
  exact hq₂.2.2.2.trans (hq.trans hq₁.2.2.2.symm)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
