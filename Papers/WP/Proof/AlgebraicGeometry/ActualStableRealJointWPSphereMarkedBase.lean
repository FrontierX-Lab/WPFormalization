import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiSwitch

/-! The unbranched covering of the affine four-marked complement. -/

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
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

def MarkedFlow.affineBase (u : ℍ) : ℂ :=
  read h₄ (Y₀ x) false (flow.anchor (π₀ u))

theorem MarkedFlow.base_loc (u : ℍ) :
    loc h₄ (Y₀ x) false (flow.affineBase u) = flow.anchor (π₀ u) :=
  finite_sheet h₄ (P₄) _ flow.anchor flow.source.1 u

theorem MarkedFlow.base_range (z : ℂ) :
    z ∈ range flow.affineBase ↔ ∀ j, loc h₄ (Y₀ x) false z ≠ marked h₄ j := by
  simp_rw [← flow.source.1, reference_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, (flow.base_loc w).symm⟩
  rintro ⟨w, hw⟩
  exact ⟨w, loc_injective h₄ (Y₀ x) false ((flow.base_loc w).trans hw)⟩

theorem MarkedFlow.base_cover :
    IsCoveringMap (rangeFactorization flow.affineBase) := by
  let p := flow.anchor ∘ π₀
  let l := loc h₄ (Y₀ x) false
  let d := read h₄ (Y₀ x) false
  have hr : ∀ y : ↥(range p), d y ∈ range flow.affineBase := by
    rintro ⟨_, w, rfl⟩
    exact ⟨w, rfl⟩
  have hl : ∀ z : ↥(range flow.affineBase), l z ∈ range p := by
    rintro ⟨_, w, rfl⟩
    exact ⟨w, (flow.base_loc w).symm⟩
  have h : Continuous (fun y : ↥(range p) => d y) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨_, u, rfl⟩
    have hm := (read_analytic h₄ (Y₀ x) false (flow.affineBase u)).continuousAt
    rw [flow.base_loc] at hm
    exact hm.comp (f := Subtype.val) (x := (⟨p u, u, rfl⟩ : ↥(range p)))
      continuous_subtype_val.continuousAt
  let K : ↥(range p) ≃ₜ ↥(range flow.affineBase) :=
    ⟨⟨fun y => ⟨d y, hr y⟩, fun z => ⟨l z, hl z⟩, by
        rintro ⟨_, w, rfl⟩
        exact Subtype.ext (flow.base_loc w), fun z => Subtype.ext (read_loc h₄ _ false z)⟩,
      h.subtype_mk _, ((loc_analytic h₄ (Y₀ x) false).continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  exact (reference_cover (R₄) flow.anchor).homeomorph_comp K

theorem MarkedFlow.base_continuous : Continuous flow.affineBase :=
  continuous_subtype_val.comp flow.base_cover.continuous

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
