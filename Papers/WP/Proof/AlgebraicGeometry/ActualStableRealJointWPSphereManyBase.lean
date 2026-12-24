import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiSwitch

/-! The common affine covering and its action on the moving disk. -/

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

def MarkedFlow.affineDisk := sheet hr (Y₀ x) flow.anchor flow.F flow.b.toSL2R

theorem MarkedFlow.affine_regular {z : ℂ} (hz : z ∈ 𝔻₀) :
    AnalyticAt ℂ flow.affineDisk z ∧ deriv flow.affineDisk z ≠ 0 :=
  sheet_regular hr (Pₙ) _ flow.anchor flow.F flow.b.toSL2R flow.source.1 flow.source.2 z hz

theorem MarkedFlow.affine_point (z : ℂ) :
    loc hr (Y₀ x) false (flow.affineDisk z) =
      flow.anchor (π₀ (flow.F.symm (diskLift flow.b.toSL2R z))) :=
  finite_sheet hr (Pₙ) _ flow.anchor flow.source.1 _

theorem MarkedFlow.affine_free (z : ℂ) (j : Fin n) :
    loc hr (Y₀ x) false (flow.affineDisk z) ≠ marked hr j := by
  rw [flow.affine_point, ← flow.source.1 j]
  exact (reference_range (Pₙ) flow.anchor _).mpr ⟨_, rfl⟩ j

def MarkedFlow.affineBase (u : ℍ) : ℂ :=
  read hr (Y₀ x) false (flow.anchor (π₀ u))

theorem MarkedFlow.base_loc (u : ℍ) :
    loc hr (Y₀ x) false (flow.affineBase u) = flow.anchor (π₀ u) :=
  finite_sheet hr (Pₙ) _ flow.anchor flow.source.1 u

theorem MarkedFlow.base_range (z : ℂ) :
    z ∈ range flow.affineBase ↔ ∀ j, loc hr (Y₀ x) false z ≠ marked hr j := by
  simp_rw [← flow.source.1, reference_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, (flow.base_loc w).symm⟩
  rintro ⟨w, hw⟩
  exact ⟨w, loc_injective hr (Y₀ x) false ((flow.base_loc w).trans hw)⟩

theorem MarkedFlow.base_cover :
    IsCoveringMap (rangeFactorization flow.affineBase) := by
  let p := flow.anchor ∘ π₀
  let l := loc hr (Y₀ x) false
  let d := read hr (Y₀ x) false
  have hr₁ : ∀ y : ↥(range p), d y ∈ range flow.affineBase := by
    rintro ⟨_, w, rfl⟩
    exact ⟨w, rfl⟩
  have hl : ∀ z : ↥(range flow.affineBase), l z ∈ range p := by
    rintro ⟨_, w, rfl⟩
    exact ⟨w, (flow.base_loc w).symm⟩
  have h : Continuous (fun y : ↥(range p) => d y) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨_, u, rfl⟩
    have hm := (read_analytic hr (Y₀ x) false (flow.affineBase u)).continuousAt
    rw [flow.base_loc] at hm
    exact hm.comp (f := Subtype.val) (x := (⟨p u, u, rfl⟩ : ↥(range p)))
      continuous_subtype_val.continuousAt
  let K : ↥(range p) ≃ₜ ↥(range flow.affineBase) :=
    ⟨⟨fun y => ⟨d y, hr₁ y⟩, fun z => ⟨l z, hl z⟩, by
        rintro ⟨_, w, rfl⟩
        exact Subtype.ext (flow.base_loc w), fun z => Subtype.ext (read_loc hr _ false z)⟩,
      h.subtype_mk _, ((loc_analytic hr (Y₀ x) false).continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  exact (reference_cover (Rₙ) flow.anchor).homeomorph_comp K

theorem MarkedFlow.base_continuous : Continuous flow.affineBase :=
  continuous_subtype_val.comp flow.base_cover.continuous

def MarkedFlow.deck (a : Wₙ) (z : ℂ) : ℂ :=
  diskRead flow.b.toSL2R⁻¹ (flow.r.val.hom a • diskLift flow.b.toSL2R z)

def MarkedFlow.projection (z : ℂ) : Surface hr (Y₀ x) :=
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

theorem MarkedFlow.affine_projection (z : ℂ) :
    loc hr (Y₀ x) false (flow.affineDisk z) = flow.projection z :=
  flow.affine_point z


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
