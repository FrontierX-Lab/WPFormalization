import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnalyticArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedJacobian

/-! Identify the scalar Jacobian test with the actual two-form on every smooth chart. -/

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



theorem coordinate_read {f : V → Raw} (x : V) (hx : x ∈ smoothOpen h₄ i)
    (h : ∀ᶠ z in 𝓝 x, (∃ _ : Smooth (Y₀ z).prestable.projection,
      UniformizedBy h₄ (Y₀ z) (f z)) ∧
      ContDiffAt ℝ 1 (coords (intrinsicFN (F₄)) ∘ toMarkedClass ∘ f) z) :
    intrinsic i x ![e₄, r₄] = fnJacobian (intrinsicFN (F₄)) (toMarkedClass ∘ f) x := by
  refine intrinsic_apply i x hx (q := toMarkedClass ∘ f) ?_ _ _
  filter_upwards [h] with y hy
  obtain ⟨hs, hu⟩ := hy.1
  exact ⟨(single_represented_iff (F₄) (by decide)).mpr hy.2, hs,
    UniformizedBy.unique h₄ _ (f y) (genusZero_uniformizes h₄ (Y₀ y)).choose_spec hu⟩

theorem pointed_iff (g : Index (families h₄) → V → ℝ) :
    PointedJacobian (hr := h₄) g ↔
      ∀ i, ∀ y ∈ smoothOpen h₄ i, 0 < intrinsic i y ![e₄, r₄] ∧
        leviCoefficient (g i) y = intrinsic i y ![e₄, r₄] := by
  constructor
  · intro h j y hy
    obtain ⟨f, hf⟩ := h j y hy
    rw [coordinate_read j (f := f) y hy (hf.mono fun _ hz => ⟨hz.1, hz.2.1⟩)]
    obtain ⟨_, _, hp, he⟩ := hf.self_of_nhds
    exact ⟨he ▸ hp, he⟩
  intro h j y hy
  obtain ⟨f, hf⟩ := marked_coordinates j y hy
  refine ⟨f, ?_⟩
  filter_upwards [hf.eventually_nhds, (smooth_open h₄ j).eventually_mem hy] with z hz hz'
  obtain ⟨hp, he⟩ := h j z hz'
  exact ⟨hz.self_of_nhds.1, hz.self_of_nhds.2, he.symm ▸ hp,
    he.trans (coordinate_read j z hz' hz)⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
