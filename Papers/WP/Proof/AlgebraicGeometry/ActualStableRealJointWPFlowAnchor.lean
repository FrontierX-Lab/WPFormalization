import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowInversePlane

/-! Actual moving coordinates and their local realization through a family chart. -/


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

def MarkedFlow.branch (a : Y × ℂ → ℂ) (q : Y × ℂ) : ℂ := flow.transit q.1 (a q)

def MarkedFlow.Anchor (w z : ℂ) (B : Y × ℂ → place) (t : place → Y × ℂ)
    (a : Y × ℂ → ℂ) : Prop :=
  a (a₀, z) = w ∧ ∀ᶠ q in 𝓝 (a₀, z), (germ) B t q ∧ ContDiffAt ℝ ∞ a q ∧
    a q ∈ 𝔻₀ ∧ flow.G q.1 (flow.projection (a q)) = B q

def MarkedFlow.Reads (w z : ℂ) (B : Y × ℂ → place) (t : place → Y × ℂ)
    (a : Y × ℂ → ℂ) : Prop :=
  flow.Anchor w z B t a ∧ ∀ᶠ q in 𝓝 (a₀, z), RegularMap (flow.branch a) q

theorem MarkedFlow.central (u : X) : flow.G a₀ u = above₀ u := by
  obtain ⟨l, v, hv, rfl⟩ := cover flow.S u
  exact centre flow.valid.1 flow.S l flow.G flow.travel hv

theorem MarkedFlow.anchor_chart (hw : w ∈ 𝔻₀)
    {B : Y × ℂ → place} {t : place → Y × ℂ}
    (hg : ∀ᶠ q in 𝓝 (a₀, z), (germ) B t q)
    (he : B (a₀, z) = above₀ (flow.projection w)) :
    ∃ a, flow.Anchor w z B t a := by
  obtain ⟨a, ha, ha'⟩ := inverse_plane flow.valid.1 flow.S flow.G flow.travel
    (T₀ := flow.b.toSL2R) hg.self_of_nhds flow.source hw he
  have hu : Tendsto a (𝓝 (a₀, z)) (𝓝 w) := ha ▸ ha'.self_of_nhds.1.continuousAt
  refine ⟨a, ha, ?_⟩
  filter_upwards [hg, ha', hu.eventually (isOpen_ball.eventually_mem hw)] with q hv hq hw'
  exact ⟨hv, hq.1, hw', hq.2⟩

theorem MarkedFlow.transit_eq (y : Y) (u : ℂ) :
    (flow.transit y u : ℂ) = inverseCayley (flow.diskMap y u) := by
  have h₁ : flow.diskMap y u = cayley (flow.transit y u) := by
    rw [diskMap, diskMove, one_smul]; rfl
  rw [h₁]
  exact congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply (flow.transit y u)).symm

theorem MarkedFlow.transit_inj (y : Y) : InjOn (flow.transit y) 𝔻₀ := by
  intro u hu v hv huv
  have he : diskLift flow.b.toSL2R u = diskLift flow.b.toSL2R v :=
    flow.F.symm.injective ((flow.U _).injective huv)
  rw [← diskRead_lift flow.b.toSL2R hu, ← diskRead_lift flow.b.toSL2R hv, he]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
