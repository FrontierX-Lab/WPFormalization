import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedRebase

/-! The new disk solution agrees with the common gauge at the anchor. -/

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

variable {flow} {w : ℂ} (B : flow.Rebase w)

theorem MarkedFlow.Rebase.anchor :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ y, B.H y z =
      cayley (flow.U y (flow.F.symm (diskLift flow.b.toSL2R z))) := by
  have ht := (flow.affine_regular (mem_ball_self one_pos)).1.continuousAt
  filter_upwards [ht.eventually B.origin, ht.eventually flow.germ] with z hz h₁ y
  have he : flow.φ (flow.affineDisk z) = B.ψ (flow.affineDisk z) := h₁.trans hz.symm
  unfold H diskMove lift
  rw [one_smul, Homeomorph.trans_apply]
  exact congrArg (fun u => cayley (flow.U y u)) (B.fixes (flow.t y) _ he)

theorem MarkedFlow.Rebase.H_zero :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (Function.uncurry B.H) (y, 0) := by
  let K (v : V × ℂ) := (c₀ v.1, v.2)
  have hk : ContDiff ℝ ∞ K := ((c₀).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have ht : Tendsto (fun y => (c₀ y, (0 : ℂ))) (𝓝 x) (𝓝 (c₀ x, 0)) :=
    (c₀).continuous.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually flow.disk] with y hy
  let A := fun v : V × ℂ => flow.U v.1 (flow.F.symm (diskLift flow.b.toSL2R v.2))
  have hv : ContDiffAt ℝ ∞ (fun v => (A v : ℂ)) (y, 0) := by
    have he : (fun v => (A v : ℂ)) = movingUpper flow.F flow.b flow.U ∘ K := by
      funext v
      simp only [A, Function.comp_apply, movingUpper, K, ContinuousLinearEquiv.symm_apply_apply]
    rw [he]
    exact hy.1.comp (y, 0) hk.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun v => cayley (A v)) (y, 0) := by
    unfold cayley
    simp only [div_eq_mul_inv]
    exact (hv.sub contDiffAt_const).mul ((hv.add contDiffAt_const).inv
      (cayley_denominator_ne_zero (A (y, 0))))
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually B.anchor] with v hv
  exact hv v.1

theorem MarkedFlow.Rebase.H_regular (h : MarkedFlow.Control i flow) (hw : w ∈ 𝔻₀) :
    ∀ᶠ v : V × ℂ in 𝓝 (x, w),
      ContDiffAt ℝ ∞ (Function.uncurry B.H) v ∧ DifferentiableAt ℂ (B.H v.1) v.2 := by
  have hg := fun z (hz : z ∈ 𝔻₀) => flow.affine_regular hz
  obtain ⟨μ, d, hμ, h₀, hd, hs, hH⟩ := lift_family hg B.support B.smooth B.origin
    flow.parameter flow.vanishes (B.lift_data h)
  have hh := holomorphic_near hw hg B.smooth B.localZero (B.lift_data h)
  exact (natural_near hμ h₀ hd hs hH B.H_zero (mem_ball_zero_iff.mp hw) hh).and hh

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
