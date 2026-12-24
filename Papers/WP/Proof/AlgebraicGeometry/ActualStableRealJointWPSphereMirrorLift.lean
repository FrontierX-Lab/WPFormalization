import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourReadout

/-! Regular lifts on the original chart before vertical reflection. -/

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


open WP.Topology.PlanarJordanBridge
open scoped Real
local notation "A₀" => ℝ × ℝ
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "I₄" => Index (families h₄)
local notation "H₄" => Identification 0 (C₄)
local notation "Φ" => sectionFN (F₄) (zero_is_section (Fᵢ))

theorem regular_coordinates (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ f : V → Raw, ∀ᶠ y in 𝓝 x, Regular f y ∧
      (∃ _ : Smooth (Y₀ y).prestable.projection, UniformizedBy h₄ (Y₀ y) (f y)) ∧
      ∀ v w : V, intrinsic i y ![v, w] =
        cuffPairing (Fᵢ) (toMarkedClass ∘ f) y v w := by
  obtain ⟨r, h⟩ := marked_coordinates i x hx
  let q := BorderedWP.toMarkedClass ∘ r
  let Q := leftProbe (F₄) (0 : Fin 1)
  let f := Q.normalizedRep ∘ q
  have he : BorderedWP.toMarkedClass ∘ f = q :=
    funext fun z => (Q.normalized (q z)).choose_spec.1
  refine ⟨f, ?_⟩
  filter_upwards [h.eventually_nhds, (smooth_open h₄ i).eventually_mem hx] with y hy hy'
  obtain ⟨⟨hs, hr⟩, hc⟩ := hy.self_of_nhds
  obtain ⟨hq, ht⟩ := smooth_parameters (Fᵢ) hc
  obtain ⟨hl, ha⟩ := ht (0 : Fin 1)
  refine ⟨four_regular (F₄) hq hl ha,
    ⟨hs, uniformization_congr hr (congrFun he y)⟩, fun v w => ?_⟩
  rw [he]
  refine intrinsic_apply i y hy' ?_ v w
  filter_upwards [hy] with z hz
  obtain ⟨hs', hf⟩ := hz.1
  exact ⟨(single_represented_iff (F₄) (by decide)).mpr hz.2, hs',
    UniformizedBy.unique h₄ _ (r z) (genusZero_uniformizes h₄ (Y₀ z)).choose_spec hf⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
