import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowSmooth

/-! Smoothness of the lifted actual marking at every ordinary point. -/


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

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


def MarkedFlow.transit (y : Y) (w : ℂ) : ℍ :=
  flow.U ((c₀).symm y) (flow.F.symm (diskLift flow.b.toSL2R w))

def MarkedFlow.diskMap (y : Y) : ℂ → ℂ :=
  diskMove flow.b.toSL2R 1 flow.F (flow.U ((c₀).symm y))

theorem MarkedFlow.centered_motion (hc : MarkedFlow.Control h i flow) :
    PlaneLift flow.G flow.projection flow.diskMap ∧ Centered (c₀ x) flow.diskMap := by
  have hl : PlaneLift flow.G flow.projection flow.diskMap := by
    apply plane_lift h i flow.valid flow.anchor flow.F flow.b flow.U (fun _ => 1)
      (fun y => by rw [one_smul, hc y])
    filter_upwards [flow.target] with y hy
    obtain ⟨hs, J, _, h₁, h₂⟩ := hy
    exact ⟨hs, J, h₁, h₂⟩
  have hz : diskLift flow.b.toSL2R 0 = flow.b := by
    have hI : cayley UpperHalfPlane.I = 0 := by simp [cayley]
    rw [diskLift, ← hI, disk_source, flow.b.toSL2R_smul_I]
  refine ⟨hl, hl.mono fun _ hy => ⟨hy.1, hy.2.1⟩, ?_, ?_⟩
  · apply plane_quiet flow.valid.1 flow.S flow.G flow.travel flow.source flow.diskMap
      (T₀ := flow.b.toSL2R) hl (mem_ball_self one_pos)
    change Quiet flow.S (flow.anchor (π₀ (flow.F.symm (diskLift flow.b.toSL2R 0))))
    rw [hz]; exact flow.quiet
  filter_upwards [flow.disk] with p hp
  have ht : Function.uncurry flow.diskMap = fun v : Y × ℂ => cayley (flow.transit v.1 v.2) := by
    funext v; simp only [diskMap, transit, Function.uncurry, diskMove, one_smul, diskLift]
  have hv : ContDiffAt ℝ ∞ (fun v : Y × ℂ => (flow.transit v.1 v.2 : ℂ)) p := hp.1
  rw [ht]
  unfold cayley
  simp only [div_eq_mul_inv]
  exact (hv.sub contDiffAt_const).mul ((hv.add contDiffAt_const).inv
    (cayley_denominator_ne_zero (flow.transit p.1 p.2)))

theorem MarkedFlow.smooth_transit (hc : MarkedFlow.Control h i flow) {w : ℂ} (hw : w ∈ 𝔻₀) :
    ∀ᶠ p in 𝓝 (c₀ x, w), ContDiffAt ℝ ∞ (fun v : Y × ℂ => (flow.transit v.1 v.2 : ℂ)) p := by
  obtain ⟨hl, hm⟩ := flow.centered_motion hc
  have hs := plane_smooth_all flow.valid.1 flow.S flow.G flow.travel flow.source flow.diskMap
    (T₀ := flow.b.toSL2R) hl hw hm
  have he : (fun v : Y × ℂ => (flow.transit v.1 v.2 : ℂ)) =
      inverseCayley ∘ Function.uncurry flow.diskMap := by
    funext v
    have h₁ : flow.diskMap v.1 v.2 = cayley (flow.transit v.1 v.2) := by
      rw [diskMap, diskMove, one_smul]; rfl
    rw [Function.comp_apply, Function.uncurry_apply_pair, h₁]
    exact congrArg UpperHalfPlane.coe
      (cayleyHomeomorph.symm_apply_apply (flow.transit v.1 v.2)).symm
  rw [he]
  filter_upwards [hs] with p hp
  have ha : ContDiffAt ℂ ω inverseCayley (flow.diskMap p.1 p.2) := by
    unfold inverseCayley
    exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id)
      (one_sub_ne_zero_of_norm_lt_one _ (diskMove_mem _ _ _ _ _))
  exact ((ha.restrict_scalars ℝ).of_le (by simp)).comp p hp

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
