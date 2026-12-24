import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueDeck

/-! Comparison of affine branches over the same physical displacement. -/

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

variable {r s : Y × ℂ → ℍ} {z : ℂ}

theorem MarkedFlow.compare (h : MarkedFlow.Control i flow) (a : W₄)
    (hr : flow.At r z) (hs : flow.At s (flow.deck a z)) :
    ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z), s p = (a : PSL2) • r p := by
  unfold MarkedFlow.At at hs
  rw [flow.deck_proj, flow.reference_deck, ← hr.2.1] at hs
  let p₀ := (c₀ x, flow.affineDisk z)
  obtain ⟨U, ho, hu, hi⟩ := (projection_local (R₄)).isLocallyInjective (s p₀)
  have hv : (a : PSL2) • r p₀ ∈ U := hs.2.1 ▸ hu
  have hc : ContinuousAt (fun p => (a : PSL2) • r p) p₀ :=
    (continuous_const_smul _).continuousAt.comp hr.1
  have ht : Tendsto (fun p : Y × ℂ => flow.t ((c₀).symm p.1)) (𝓝 p₀) (𝓝 0) := by
    have hk : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 p₀) (𝓝 x) := by
      simpa [Function.comp_def, p₀] using ((c₀).symm.continuous.comp continuous_fst).tendsto p₀
    rw [← flow.vanishes]
    exact flow.parameter.continuousAt.tendsto.comp hk
  obtain ⟨e, he⟩ := perturbation h.1 h.2.1
  filter_upwards [hr.2.2, hs.2.2, ht.eventually he, hc.eventually (ho.eventually_mem hv),
    hs.1.eventually (ho.eventually_mem hu)] with p h₁ h₂ hf h₃ h₅
  have he' : flow.affineBase (s p) = flow.affineBase (r p) := by
    apply (e (flow.t ((c₀).symm p.1))).injective
    rw [hf.1, hf.1, h₁.2, h₂.2]
  apply hi h₅ h₃
  rw [projection_deck]
  exact flow.anchor.injective (by rw [← flow.base_loc, ← flow.base_loc, he'])

theorem MarkedFlow.compare_mobius (h : MarkedFlow.Control i flow) (a : W₄)
    (hr : flow.At r z) (hs : flow.At s (flow.deck a z)) :
    ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z), ∃ A : SL₂,
      proj A = (flow.f ((c₀).symm p.1)).val.hom a ∧
      fibreMap (flow.branch s) p =ᶠ[𝓝 p.2] mobiusComplex A ∘ fibreMap (flow.branch r) p := by
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 (c₀ x, flow.affineDisk z)) (𝓝 x) := by
    simpa [Function.comp_def] using
      ((c₀).symm.continuous.comp continuous_fst).tendsto (c₀ x, flow.affineDisk z)
  filter_upwards [ht.eventually flow.equiv, (flow.compare h a hr hs).eventually_nhds]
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

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
