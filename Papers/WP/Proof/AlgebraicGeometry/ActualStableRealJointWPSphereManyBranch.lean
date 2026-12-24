import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManySource
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyMove

/-! Common inverse branches at every point of the developing disk. -/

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

theorem MarkedFlow.branches (h : MarkedFlow.Control hₙ i flow) {w : ℂ} (hw : w ∈ 𝔻₀) :
    ∃ r : Y × ℂ → ℍ, ∀ᶠ z in 𝓝 w, flow.At r z := by
  obtain ⟨B⟩ := flow.rebase h w
  obtain ⟨hg, hd⟩ := flow.affine_regular hw
  let G := flow.affineDisk
  let l := HasStrictDerivAt.localInverse G (deriv G w) w hg.hasStrictDerivAt hd
  have hl : AnalyticAt ℂ l (G w) := hg.analyticAt_localInverse hd
  have h₁ : ∀ᶠ z in 𝓝 w, l (G z) = z := hg.hasStrictDerivAt.eventually_left_inverse hd
  have h₂ : ∀ᶠ z in 𝓝 (G w), G (l z) = z := hg.hasStrictDerivAt.eventually_right_inverse hd
  let a := fun p : Y × ℂ => l p.2
  have ha : AnalyticAt ℂ a (c₀ x, G w) := hl.comp (f := Prod.snd)
    (show AnalyticAt ℂ Prod.snd (c₀ x, G w) from analyticAt_snd)
  have hn : deriv (fibreMap a (c₀ x, G w)) (G w) ≠ 0 := by
    refine Uniformization.deriv_ne_zero_of_injOn hl h₂ ?_
    intro x hx y hy he
    exact hx.symm.trans ((congrArg G he).trans hy)
  have ht : Tendsto (leafMove a) (𝓝 (c₀ x, G w)) (𝓝 (c₀ x, w)) := by
    have hk : leafMove a (c₀ x, G w) = (c₀ x, w) := Prod.ext rfl h₁.self_of_nhds
    exact hk ▸
      (show AnalyticAt ℂ (leafMove a) (c₀ x, G w) from analyticAt_fst.prod ha).continuousAt
  let r := B.sourceLift ∘ leafMove a
  have hr : ∀ᶠ p in 𝓝 (c₀ x, G w), RegularMap (flow.branch r) p ∧
      flow.affineBase (r p) + finitePatches flow.φ (flow.t ((c₀).symm p.1))
        (flow.affineBase (r p)) = p.2 := by
    filter_upwards [leafMove_near ha hn, ht.eventually (B.source_regular h hw),
      continuousAt_snd.eventually h₂] with p hp he hv
    exact ⟨(leafMove_regular hp.1 hp.2 he.1).1, he.2.trans hv⟩
  have hk : Tendsto (fun z => (c₀ x, G z)) (𝓝 w) (𝓝 (c₀ x, G w)) :=
    tendsto_const_nhds.prodMk_nhds hg.continuousAt
  refine ⟨r, ?_⟩
  filter_upwards [hk.eventually hr.eventually_nhds, h₁, isOpen_ball.eventually_mem hw,
    hk.eventually ha.eventually_analyticAt] with z hz hl' hw' ha'
  have he : leafMove a (c₀ x, G z) = (c₀ x, z) := Prod.ext rfl hl'
  have hc : ContinuousAt B.sourceLift (leafMove a (c₀ x, G z)) := by
    rw [he]
    exact B.source_continuous hw'
  have hs : AnalyticAt ℂ (leafMove a) (c₀ x, G z) := analyticAt_fst.prod ha'
  exact ⟨hc.comp hs.continuousAt, (congrArg B.sourceLift he).trans (B.source_center z), hz⟩


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
