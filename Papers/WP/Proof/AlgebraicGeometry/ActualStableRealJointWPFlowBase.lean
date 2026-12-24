import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl

/-! Deck action on the uniformizing disk of an arbitrary smooth fibre. -/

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


local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)

def MarkedFlow.deck (a : Wₙ) (z : ℂ) : ℂ :=
  diskRead flow.b.toSL2R⁻¹ (flow.r.val.hom a • diskLift flow.b.toSL2R z)

def MarkedFlow.projection (z : ℂ) : Surface h (Y₀ x) :=
  flow.anchor (π₀ (flow.F.symm (diskLift flow.b.toSL2R z)))

theorem MarkedFlow.deck_mem (a : Wₙ) (z : ℂ) : flow.deck a z ∈ 𝔻₀ :=
  diskRead_mem _ _

theorem MarkedFlow.lift_deck (a : Wₙ) (z : ℂ) :
    diskLift flow.b.toSL2R (flow.deck a z) = flow.r.val.hom a • diskLift flow.b.toSL2R z := by
  unfold MarkedFlow.deck
  simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹
    (flow.r.val.hom a • diskLift flow.b.toSL2R z)

theorem MarkedFlow.deck_one {z : ℂ} (hz : z ∈ 𝔻₀) : flow.deck 1 z = z := by
  rw [MarkedFlow.deck, map_one, one_smul, diskRead_lift _ hz]

theorem MarkedFlow.deck_mul (a b : Wₙ) (z : ℂ) :
    flow.deck (a * b) z = flow.deck a (flow.deck b z) := by
  rw [MarkedFlow.deck, map_mul, mul_smul, ← flow.lift_deck]
  rfl

theorem MarkedFlow.reference_deck (a : Wₙ) (z : ℂ) :
    flow.F.symm (diskLift flow.b.toSL2R (flow.deck a z)) =
      (a : PSL2) • flow.F.symm (diskLift flow.b.toSL2R z) := by
  apply flow.F.injective
  rw [flow.F.apply_symm_apply, flow.lift_deck, flow.base, flow.F.apply_symm_apply]

theorem MarkedFlow.deck_proj (a : Wₙ) (z : ℂ) :
    flow.projection (flow.deck a z) = flow.projection z := by
  rw [projection,flow.reference_deck,projection_deck]
  rfl

theorem MarkedFlow.projection_smooth {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ flow.projection z :=
  plane_smooth h _ flow.b.toSL2R flow.source hz

theorem MarkedFlow.projection_inj {z : ℂ} (hz : z ∈ 𝔻₀) :
    ∃ r : ℝ, 0 < r ∧ InjOn flow.projection (ball z r) := by
  obtain ⟨U,hU,he⟩ := plane_inj h _ flow.b.toSL2R flow.anchor flow.F hz
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨d,hd,he.mono hb⟩

theorem MarkedFlow.projection_onto (u : Surface h (Y₀ x))
    (hu : ∀ j, u ≠ marked h j) : ∃ z ∈ 𝔻₀, flow.projection z = u := by
  obtain ⟨q,hq⟩ := (reference_range Pₙ flow.anchor u).mp
    (fun j => by rw [flow.source.1]; exact hu j)
  refine ⟨_,diskRead_mem flow.b.toSL2R⁻¹ (flow.F q),?_⟩
  have he := diskLift_read flow.b.toSL2R⁻¹ (flow.F q)
  rw [inv_inv] at he
  rw [projection,he,flow.F.symm_apply_apply]
  exact hq

local notation "L₀" => classicalLift (Wₙ) (And.right (Subtype.property (Subtype.val (Rₙ))))
local notation "Δ₀" => linearGroup (Subtype.val (Rₙ))

theorem MarkedFlow.projection_eq (z : ℂ) {w : ℂ} (hw : w ∈ 𝔻₀) :
    flow.projection z = flow.projection w ↔ ∃ a : Wₙ, flow.deck a z = w := by
  constructor
  · intro hh
    have he := (oldPoint_isOpenEmbedding Δ₀).injective (flow.anchor.injective hh)
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Δ₀ _ _).mp he
    let a := (L₀).equivalence d
    have hs : (a : PSL2) • flow.F.symm (diskLift flow.b.toSL2R z) =
        flow.F.symm (diskLift flow.b.toSL2R w) := by
      exact (lift_action (Wₙ) L₀ d _).trans hd
    refine ⟨a,?_⟩
    rw [← flow.reference_deck] at hs
    rw [← diskRead_lift flow.b.toSL2R (flow.deck_mem a z), ← diskRead_lift flow.b.toSL2R hw,
      flow.F.symm.injective hs]
  rintro ⟨a,rfl⟩
  exact (flow.deck_proj a z).symm

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
