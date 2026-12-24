import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedPosition

/-! Hyperbolic density in a noncritical change of the marked coordinate. -/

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



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open Physical.Liouville
variable {Γ : Subgroup SL(2, ℝ)}
    {f g : ℂ → FilledPoint Γ} {r : ℝ} {t : ℂ → ℂ} {z : ℂ}

theorem read_reparam (h : ReadsArea g (t z) r) (ht : AnalyticAt ℂ t z)
    (hn : deriv t z ≠ 0) (he : f =ᶠ[𝓝 z] g ∘ t) :
    ReadsArea f z (r + Real.log (Complex.normSq (deriv t z))) := by
  obtain ⟨b, hb, he'⟩ := h
  refine ⟨b ∘ t, ⟨hb.1, hb.2.1.comp z ht.differentiableAt, ?_⟩, ?_⟩
  · rw [Real.exp_add, Real.exp_log (Complex.normSq_pos.mpr hn),
      deriv_comp z hb.2.1 ht.differentiableAt, Complex.normSq_mul, ← hb.2.2,
      Function.comp_apply]
    ring
  filter_upwards [ht.eventually_analyticAt, ht.continuousAt.eventually he', he]
    with w hw hh hf
  obtain ⟨hd, v, hv, hv'⟩ := hh
  exact ⟨hd.comp w hw.differentiableAt, v, hv, hf.trans hv'⟩

theorem read_param {D : U₄} [Smooth D.prestable.projection]
    (U : UniformizesCurves h₄) (A : Disk D.prestable.projection) {a : ℂ → ℂ}
    (hz : t z ∈ ball 0 A.r) (ho : ∀ j, A.point (t z) ≠ D.prestable.marks j)
    (ht : AnalyticAt ℂ t z) (hn : deriv t z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, loc h₄ D false (a w) = parametrization h₄ A (t w)) :
    ReadsArea (develop h₄ U D ∘ loc h₄ D false ∘ a) z
      (hyperbolicLog h₄ U A (t z) + Real.log (Complex.normSq (deriv t z))) := by
  obtain ⟨b, hb⟩ := regular_area (uniformized_disk h₄ (develop h₄ U D) A hz)
    (hyperbolic_ordinary h₄ U A hz ho)
  refine read_reparam (g := develop h₄ U D ∘ parametrization h₄ A) ?_ ht hn ?_
  · exact ⟨b, hb.self_of_nhds.2.2.1, hb.mono fun _ hw => ⟨hw.1.differentiableAt, hw.2.2.2.2⟩⟩
  exact he.mono fun _ hw => congrArg (develop h₄ U D) hw

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
