import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCapped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnalyticJacobian

/-! Real analyticity of the measured four-ended coefficient on the original chart. -/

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
variable (i : Index (families h₄))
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


theorem intrinsic_word_chart (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ f : V → Raw, AnalyticTraces f x ∧
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Y₀ z).prestable.projection, UniformizedBy h₄ (Y₀ z) (f z)) ∧
      (fun z => intrinsic i z ![e₄, r₄]) =ᶠ[𝓝 x]
        fnJacobian (intrinsicFN (F₄)) (toMarkedClass ∘ f) := by
  obtain ⟨f, hu, ht⟩ := marked_traces i x hx
  have h := coordinates_of_trace_lifts (F₄) (v := f) ht
  refine ⟨f, analytic_traces_of_lifts ht, hu, ?_⟩
  filter_upwards [(smooth_open h₄ i).eventually_mem hx, hu.eventually_nhds,
    (h.eventually (by simp)).eventually_nhds] with z hz hv hc
  refine intrinsic_apply i z hz (q := toMarkedClass ∘ f) ?_ e₄ r₄
  filter_upwards [hc, hv] with w hw hw'
  obtain ⟨hs, he⟩ := hw'
  exact ⟨(single_represented_iff (F₄) (by decide)).mpr hw, hs,
    UniformizedBy.unique h₄ _ (f w) (genusZero_uniformizes h₄ (Y₀ w)).choose_spec he⟩

theorem intrinsic_analytic (x : V) (hx : x ∈ smoothOpen h₄ i) :
    AnalyticAt ℝ (fun z => intrinsic i z ![e₄, r₄]) x := by
  obtain ⟨f, ht, _, he⟩ := intrinsic_word_chart i x hx
  exact (analytic_jacobian (F₄) ht).congr he.symm

theorem intrinsic_word_sign (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ f : V → Raw, AnalyticTraces f x ∧
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Y₀ z).prestable.projection, UniformizedBy h₄ (Y₀ z) (f z)) ∧
      let J := wordJacobian (F₄) f x (0 : Fin 1)
      let s := wordScale (F₄) (f x) (0 : Fin 1)
      0 < s ∧ J = s * intrinsic i x ![e₄, r₄] ∧ (0 < intrinsic i x ![e₄, r₄] ↔ 0 < J) := by
  obtain ⟨f, ht, hu, he⟩ := intrinsic_word_chart i x hx
  have h : SmoothTraces f x := fun a => (ht a).contDiffAt
  refine ⟨f, ht, hu, word_scale_pos (F₄) _ _, ?_⟩
  have hz : intrinsic i x ![e₄, r₄] = fnJacobian (intrinsicFN (F₄)) (toMarkedClass ∘ f) x :=
    he.self_of_nhds
  rw [hz]
  exact ⟨word_jacobian (F₄) h _ rfl, four_trace_sign (F₄) h⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
