import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedMetric

/-! A branch of the actual marked surface computes the same hyperbolic logarithm. -/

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

theorem BasedPlane.reads (V₀ : UniformizesCurves h₄) {D : U₄}
    [Smooth D.prestable.projection] {E : Cₛ ≃ₜ Surface h₄ D} {U : ℍ ≃ₜ ℍ}
    (h : BasedPlane D E U) (f : ℂ → Surface h₄ D) (g : ℂ → ℍ)
    {p : ℂ} {r : ℝ} (hg : PullMetric r (fun z => ↑(g z)) p)
    (hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun w => (g w : ℂ)) z)
    (he : ∀ᶠ z in 𝓝 p, f z = E (π₀ (U.symm (g z)))) :
    ReadsArea (develop h₄ V₀ D ∘ f) p r := by
  obtain ⟨A, ha⟩ := h.read V₀
  refine ⟨_, mobius_pull A hg, ?_⟩
  filter_upwards [hd, he] with w hw hv
  refine ⟨(mobius_derivative A (z := g w) (g w).im_pos).1.comp w hw,
    A • g w, ?_, ?_⟩
  · rw [Function.comp_apply, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rw [Function.comp_apply, hv, ha]

def MarkedFlow.affineDisk := sheet h₄ (Y₀ x) flow.anchor flow.F flow.b.toSL2R

theorem MarkedFlow.affine_regular {z : ℂ} (hz : z ∈ 𝔻₀) :
    AnalyticAt ℂ flow.affineDisk z ∧ deriv flow.affineDisk z ≠ 0 :=
  sheet_regular h₄ (P₄) _ flow.anchor flow.F flow.b.toSL2R flow.source.1 flow.source.2 z hz

theorem MarkedFlow.affine_point (z : ℂ) :
    loc h₄ (Y₀ x) false (flow.affineDisk z) =
      flow.anchor (π₀ (flow.F.symm (diskLift flow.b.toSL2R z))) :=
  finite_sheet h₄ (P₄) _ flow.anchor flow.source.1 _

theorem MarkedFlow.affine_free (z : ℂ) (j : Fin 4) :
    loc h₄ (Y₀ x) false (flow.affineDisk z) ≠ marked h₄ j := by
  rw [flow.affine_point, ← flow.source.1 j]
  exact (reference_range (P₄) flow.anchor _).mpr ⟨_, rfl⟩ j

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
