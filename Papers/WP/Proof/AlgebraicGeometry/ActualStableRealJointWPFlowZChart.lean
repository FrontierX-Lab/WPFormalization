import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowZ

/-! Local description of the smooth global current. -/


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

theorem MarkedFlow.reads_near (ha : flow.Reads w z B t a) :
    ∀ᶠ u in 𝓝 z, flow.Reads (a (a₀, u)) u B t a := by
  have ht : Tendsto (fun u => (a₀, u)) (𝓝 z) (𝓝 (a₀, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually ha.1.2.eventually_nhds, ht.eventually ha.2.eventually_nhds]
    with u hu hu'
  exact ⟨⟨rfl, hu⟩, hu'⟩

theorem MarkedFlow.Z_near (hc : MarkedFlow.Control h i flow) (v : V)
    (ha : flow.Reads w z B t a) :
    flow.Z hc v ∘ fibreMap a (a₀, z) =ᶠ[𝓝 z] flow.localZ a v := by
  filter_upwards [flow.reads_near ha] with u hu
  exact flow.Z_at hc v hu

theorem MarkedFlow.Z_chart (hc : MarkedFlow.Control h i flow)
    (v : V) (ha : flow.Reads w z B t a) {D : ℂ → ℂ}
    (hd : AnalyticAt ℂ D w) (hw : D w = z)
    (he : ∀ᶠ u in 𝓝 w, B (a₀, D u) = above₀ (flow.projection u)) :
    ContDiffAt ℝ ∞ (flow.Z hc v) w := by
  have hw₀ : w ∈ 𝔻₀ := ha.1.1 ▸ ha.1.2.self_of_nhds.2.2.1
  obtain ⟨r,hr,hi⟩ := flow.projection_inj hw₀
  have ht : Tendsto D (𝓝 w) (𝓝 z) := hw ▸ hd.continuousAt
  have hs : Tendsto (fun u => (a₀, D u)) (𝓝 w) (𝓝 (a₀, z)) :=
    tendsto_const_nhds.prodMk_nhds ht
  have hp : Tendsto (fun u => a (a₀, D u)) (𝓝 w) (𝓝 w) := by
    have hp' := ha.1.2.self_of_nhds.2.1.continuousAt.tendsto.comp hs
    rwa [ha.1.1] at hp'
  obtain ⟨_,hm⟩ := marked_current Jₙ ha.2
  have hm' : ContDiffAt ℝ ∞ (flow.localZ a v) (D w) := by
    rw [hw]; exact (hm (c₀ v)).2.1
  apply (hm'.comp _ (hd.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [ht.eventually (flow.reads_near ha), he, hp.eventually (ball_mem_nhds _ hr),
    ball_mem_nhds _ hr] with u hu he' hp' hu'
  have hh := above_inj ((flow.anchor_base hu.1).symm.trans he')
  exact (congrArg (flow.Z hc v) (hi hp' hu' hh).symm).trans (flow.Z_at hc v hu)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
