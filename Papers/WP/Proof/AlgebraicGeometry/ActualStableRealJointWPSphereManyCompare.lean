import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBranch

/-! The actual moving sphere gives injectivity and covariance of the affine branches. -/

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

theorem MarkedFlow.deck_proj (a : Wₙ) (z : ℂ) :
    flow.affineDisk (flow.deck a z) = flow.affineDisk z := by
  apply loc_injective hₙ (Y₀ x) false
  rw [flow.affine_point, flow.affine_point, flow.reference_deck, projection_deck]

theorem MarkedFlow.displacement_injective :
    ∀ᶠ y in 𝓝 x, Function.Injective (fun u => u + finitePatches flow.φ (flow.t y) u) := by
  filter_upwards [flow.target] with y hy
  obtain ⟨hs,J,_,_,hJ⟩ := hy
  intro u v he
  apply loc_injective hₙ (Y₀ x) false
  apply J.injective
  rw [hJ,hJ]
  exact congrArg (loc hₙ (Y₀ y) false) he

variable {r s : Model (WP.dimension 0 n) × ℂ → ℍ} {z : ℂ}

theorem MarkedFlow.compare (a : Wₙ)
    (hr : flow.At r z) (hs : flow.At s (flow.deck a z)) :
    ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z), s p = (a : PSL2) • r p := by
  unfold MarkedFlow.At at hs
  rw [flow.deck_proj, flow.reference_deck, ← hr.2.1] at hs
  let p₀ := (c₀ x, flow.affineDisk z)
  obtain ⟨U, ho, hu, hi⟩ := (projection_local (Rₙ)).isLocallyInjective (s p₀)
  have hv : (a : PSL2) • r p₀ ∈ U := hs.2.1 ▸ hu
  have hc : ContinuousAt (fun p => (a : PSL2) • r p) p₀ :=
    (continuous_const_smul _).continuousAt.comp hr.1
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 p₀) (𝓝 x) := by
    simpa [Function.comp_def, p₀] using ((c₀).symm.continuous.comp continuous_fst).tendsto p₀
  filter_upwards [hr.2.2, hs.2.2, ht.eventually flow.displacement_injective,
    hc.eventually (ho.eventually_mem hv), hs.1.eventually (ho.eventually_mem hu)]
    with p h₁ h₂ hf h₃ h₅
  have he' : flow.affineBase (s p) = flow.affineBase (r p) := hf (h₂.2.trans h₁.2.symm)
  apply hi h₅ h₃
  rw [projection_deck]
  exact flow.anchor.injective (by rw [← flow.base_loc, ← flow.base_loc, he'])

theorem MarkedFlow.compare_mobius (a : Wₙ)
    (hr : flow.At r z) (hs : flow.At s (flow.deck a z)) :
    ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z), ∃ A : SL₂,
      proj A = (flow.f ((c₀).symm p.1)).val.hom a ∧
      fibreMap (flow.branch s) p =ᶠ[𝓝 p.2] mobiusComplex A ∘ fibreMap (flow.branch r) p := by
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 (c₀ x, flow.affineDisk z)) (𝓝 x) := by
    simpa [Function.comp_def] using
      ((c₀).symm.continuous.comp continuous_fst).tendsto (c₀ x, flow.affineDisk z)
  filter_upwards [ht.eventually flow.equiv, (flow.compare a hr hs).eventually_nhds]
    with p hp hc
  obtain ⟨A, ha⟩ := QuotientGroup.mk_surjective ((flow.f ((c₀).symm p.1)).val.hom a)
  change proj A = (flow.f ((c₀).symm p.1)).val.hom a at ha
  have hh : Tendsto (fun w => (p.1, w)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨A, ha, ?_⟩
  filter_upwards [hh.eventually hc] with w hw
  simp only [fibreMap, MarkedFlow.branch, Function.comp_apply, mobiusComplex,
    UpperHalfPlane.ofComplex_apply, hw]
  rw [hp, ← ha]
  rfl


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
