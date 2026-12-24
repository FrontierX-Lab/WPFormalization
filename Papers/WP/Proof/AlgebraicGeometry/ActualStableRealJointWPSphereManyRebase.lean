import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyAuxiliary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyUpdate

/-! Lift a local change of one displacement without changing the marked target. -/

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


theorem MarkedFlow.t_continuous : ContinuousAt flow.t x :=
  continuousAt_pi.mpr fun j => (flow.parameter j).continuousAt

structure MarkedFlow.Rebase (w : ℂ) where
  ψ : Iₙ → ℂ → ℂ
  j : (Iₙ → ℂ) → ℍ ≃ₜ ℍ
  support : ∀ l, HasCompactSupport (ψ l)
  smooth : ∀ l, ContDiff ℝ 1 (ψ l)
  origin : ∀ l, ψ l =ᶠ[𝓝 (flow.affineDisk 0)] 0
  localZero : ∀ l, ψ l =ᶠ[𝓝 (flow.affineDisk w)] 0
  apart : ∀ y, ∃ l, ∀ k, k ≠ l → ψ k =ᶠ[𝓝 y] 0
  continuous : ∀ u, ContinuousAt (fun v : (Iₙ → ℂ) × ℍ => j v.1 v.2) (0, u)
  identity : ∀ u, j 0 u = u
  fixes : ∀ t u, (∀ l, flow.φ l (flow.affineBase u) = ψ l (flow.affineBase u)) → j t u = u
  move : ∀ᶠ y in 𝓝 x, ∀ u, flow.affineBase (j (flow.t y) u) +
    finitePatches flow.φ (flow.t y) (flow.affineBase (j (flow.t y) u)) =
    flow.affineBase u + finitePatches ψ (flow.t y) (flow.affineBase u)

theorem MarkedFlow.rebase (h : MarkedFlow.Control hₙ i flow) (w : ℂ) :
    Nonempty (flow.Rebase w) := by
  obtain ⟨l,ψ,hs,hc,ha,hw,hd,hk,hz,hm⟩ := flow.auxiliary h w
  obtain ⟨j,hj,he,hf,ht⟩ :=
    switch_bump flow.base_cover (h.1 l) (h.2.1 l) (hs l) (hc l) hm
  obtain ⟨e,he'⟩ := perturbation (h.1 l) (h.2.1 l)
  obtain ⟨g,hg⟩ := perturbation (hs l) (hc l)
  refine ⟨⟨ψ,fun t => j (t l),hs,hc,ha,hw,hd,?_,he,fun t u h' => hf (t l) u (h' l),?_⟩⟩
  · intro u
    exact (hj u).comp (f := fun v : (Iₙ → ℂ) × ℍ => (v.1 l,v.2)) (x := (0,u))
      (((continuous_apply l).comp continuous_fst).continuousAt.prodMk continuousAt_snd)
  have h₀ : Tendsto (fun y => flow.t y l) (𝓝 x) (𝓝 0) := by
    simpa only [flow.vanishes,Pi.zero_apply] using (flow.parameter l).continuousAt.tendsto
  filter_upwards [h₀.eventually ht,h₀.eventually he',h₀.eventually hg] with y hy hy' hy'' u
  exact patch_update l flow.disjoint hk hz (e _) (g _) hy'.1 hy''.1 (hy u)

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
