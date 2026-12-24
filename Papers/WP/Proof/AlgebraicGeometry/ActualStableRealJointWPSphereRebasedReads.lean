import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedCurrent

/-! Exact hyperbolic density in the fixed affine coordinate of a marked branch. -/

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

theorem MarkedFlow.branch_reads (V₀ : UniformizesCurves h₄)
    {r : Y × ℂ → ℍ} {z : ℂ} (hr : flow.At r z) :
    ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z),
      ∃ _ : Smooth ((domains h₄).curve i p.1).prestable.projection,
        let D := (domains h₄).curve i p.1
        ReadsArea (develop h₄ V₀ D ∘ loc h₄ D false) p.2 (poincareLog (flow.branch r) p) := by
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 (c₀ x, flow.affineDisk z)) (𝓝 x) := by
    simpa [Function.comp_def] using
      ((c₀).symm.continuous.comp continuous_fst).tendsto (c₀ x, flow.affineDisk z)
  filter_upwards [ht.eventually flow.target, hr.2.2.eventually_nhds] with p hs hg
  rcases p with ⟨y, z⟩
  obtain ⟨u, rfl⟩ := (c₀).surjective y
  let R := fun w : V => ∃ (_ : Smooth (Y₀ w).prestable.projection)
    (J : Surface h₄ (Y₀ x) ≃ₜ Surface h₄ (Y₀ w)),
    UniformizedBy h₄ (Y₀ w) (flow.f w) ∧
    BasedPlane (Y₀ w) (flow.anchor.trans J) (flow.U w) ∧
    ∀ a, J (loc h₄ (Y₀ x) false a) = loc h₄ (Y₀ w) false (a + flow.t w * flow.φ a)
  change R ((c₀).symm (c₀ u)) at hs
  rw [ContinuousLinearEquiv.symm_apply_apply] at hs
  obtain ⟨hD, J, _, hb, hJ⟩ := hs
  let g := fun w => flow.U u (r (c₀ u, w))
  have he : (fun w => (g w : ℂ)) = fibreMap (flow.branch r) (c₀ u, z) := by
    funext w
    simp only [fibreMap, MarkedFlow.branch, g, ContinuousLinearEquiv.symm_apply_apply]
  have hi : Tendsto (fun w => (c₀ u, w)) (𝓝 z) (𝓝 (c₀ u, z)) :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨hD, hb.reads V₀ _ g ?_ ?_ ?_⟩
  · rw [he]
    exact hg.self_of_nhds.1.pull
  · rw [he]
    filter_upwards [hi.eventually hg] with w hw using hw.1.2.2.1
  filter_upwards [hi.eventually hg] with w hw
  have hv := hw.2
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hv
  change loc h₄ (Y₀ u) false w =
    J (flow.anchor (π₀ ((flow.U u).symm (flow.U u (r (c₀ u, w))))))
  rw [Homeomorph.symm_apply_apply, ← flow.base_loc, hJ, hv]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
