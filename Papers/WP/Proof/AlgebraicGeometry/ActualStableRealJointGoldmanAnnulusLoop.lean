import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusRead

/-! A once-traversed circle has a lifted period bounded by the conformal modulus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open scoped unitInterval
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

open WP.Topology.PlanarJordanBridge
local notation "S₁" => Metric.sphere (0 : ℂ) 1

open Function.Periodic
variable {r R d L h : ℝ}

theorem annulus_loop (hr : 0 < r) (hd : r < d) (hR : d < R) (e : S₁ ≃ₜ S₁) :
    ∃ (a : ℝ) (u : C(I, ℍ)), |a| ≤ annulusPeriod r R ∧
      u 1 = Axial.diagonal a • u 0 ∧
      (∀ t, annulusMap r R (u t) = d * (e (circleParam t) : ℂ)) ∧
      ∀ z, annulusMap r R (Axial.diagonal a • z) = annulusMap r R z := by
  obtain ⟨θ, he, ht⟩ := annulus_phase e
  obtain ⟨h, hh, hk, hw⟩ := annulus_height hr hd hR
  let L := annulusPeriod r R
  let a := (θ 1 - θ 0) * L / (2 * π)
  let u : C(I, ℍ) :=
    ⟨fun t => rayLift L h hh hk (θ t), (ray_continuous L hh hk).comp θ.continuous⟩
  have hp : Circle.exp (θ 1) = Circle.exp (θ 0) := by
    rw [he, he]
    exact congrArg e circleParam_closes.symm
  refine ⟨a, u, ?_, ray_translate L hh hk _ _, ?_, ray_periodic hr (hd.trans hR) hp⟩
  · have hl : 0 < L := annulus_positive hr (hd.trans hR)
    rw [show a = _ from rfl]
    change |(θ 1 - θ 0) * L / (2 * π)| ≤ L
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos Real.two_pi_pos,
      div_le_iff₀ Real.two_pi_pos, mul_comm L]
    exact mul_le_mul_of_nonneg_right ht hl.le
  intro t
  change annulusMap r R (rayLift (annulusPeriod r R) h hh hk (θ t)) = _
  rw [ray_read hr (hd.trans hR) hh hk hw, he]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
