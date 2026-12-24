import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBranch

/-! The branch logarithm reads the metric of the actual varying marked sphere. -/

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

variable {n : ℕ} {hₙ : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hₙ)}
local notation "Y₀" u:max => Pieces.curve (domains hₙ) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hₙ
local notation "Pₙ" => actualWPPeripheral 0 n hₙ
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
    [Smooth ((domains hₙ).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hₙ i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension 0 n)

theorem MarkedFlow.branch_reads (V₀ : UniformizesCurves hₙ)
    {r : Y × ℂ → ℍ} {z : ℂ} (hr : flow.At r z) :
    ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z),
      ∃ _ : Smooth ((domains hₙ).curve i p.1).prestable.projection,
        let D := (domains hₙ).curve i p.1
        ReadsArea (develop hₙ V₀ D ∘ loc hₙ D false) p.2 (poincareLog (flow.branch r) p) := by
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 (c₀ x, flow.affineDisk z)) (𝓝 x) := by
    simpa [Function.comp_def] using
      ((c₀).symm.continuous.comp continuous_fst).tendsto (c₀ x, flow.affineDisk z)
  filter_upwards [ht.eventually flow.target, hr.2.2.eventually_nhds] with p hs hg
  rcases p with ⟨y, z⟩
  obtain ⟨u, rfl⟩ := (c₀).surjective y
  let R := fun w : V => ∃ (_ : Smooth (Y₀ w).prestable.projection)
    (J : Surface hₙ (Y₀ x) ≃ₜ Surface hₙ (Y₀ w)),
    UniformizedBy hₙ (Y₀ w) (flow.f w) ∧
    BasedPlane hₙ (Y₀ w) (flow.anchor.trans J) (flow.U w) ∧
    ∀ a, J (loc hₙ (Y₀ x) false a) = loc hₙ (Y₀ w) false (a + finitePatches flow.φ (flow.t w) a)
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
  change loc hₙ (Y₀ u) false w =
    J (flow.anchor (π₀ ((flow.U u).symm (flow.U u (r (c₀ u, w))))))
  rw [Homeomorph.symm_apply_apply, ← flow.base_loc, hJ, hv]


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
