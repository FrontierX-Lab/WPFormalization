import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusRay

/-! The projection and period of the lifted circular path. -/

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

theorem ray_parameter (hL : 0 < L) (s : ℝ) :
    qParam L ↑(s * L / (2 * π)) = (Circle.exp s : ℂ) := by
  rw [qParam, Circle.coe_exp]
  congr 1
  push_cast
  have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem ray_read (hr : 0 < r) (hR : r < R) (hh : 0 < h) (hk : h < π)
    (hd : R * Real.exp (-2 * π * h / annulusPeriod r R) = d) (s : ℝ) :
    annulusMap r R (rayLift (annulusPeriod r R) h hh hk s) = d * (Circle.exp s : ℂ) := by
  let L := annulusPeriod r R
  have he : (rayLog L h s).im = h := by
    simp only [Complex.add_im, rayLog, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hy : Complex.log (rayLift L h hh hk s) = rayLog L h s :=
    Complex.log_exp (by rw [he]; linarith [Real.pi_pos]) (he.trans_le hk.le)
  rw [annulusMap, hy, rayLog]
  have hz := ray_parameter (annulus_positive hr hR) s
  change qParam L _ = _ at hz
  have hv : qParam L (↑h * Complex.I) = ↑(Real.exp (-2 * π * h / L)) := by
    rw [qParam, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [show 2 * (π : ℂ) * Complex.I * (↑h * Complex.I) =
      2 * π * h * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
    ring
  have hm (x y : ℂ) : qParam L (x + y) = qParam L x * qParam L y := by
    rw [qParam, qParam, qParam, mul_add, add_div, Complex.exp_add]
  rw [hm, hz, hv, ← hd, Complex.ofReal_mul]
  change (R : ℂ) * (↑(Circle.exp s) * ↑(Real.exp (-2 * π * h / L))) = _
  unfold L
  ring

theorem ray_periodic (hr : 0 < r) (hR : r < R) {s t : ℝ}
    (hs : Circle.exp t = Circle.exp s) (z : ℍ) :
    annulusMap r R (Axial.diagonal ((t - s) * annulusPeriod r R / (2 * π)) • z) =
      annulusMap r R z := by
  let a := (t - s) * annulusPeriod r R / (2 * π)
  have hx : (z : ℂ) ≠ 0 := fun hz => z.im_ne_zero (congrArg Complex.im hz)
  have hg : ((Axial.diagonal a • z : ℍ) : ℂ) = (Real.exp a : ℂ) * z := by
    rw [diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  have hq : qParam (annulusPeriod r R) a = 1 := by
    rw [ray_parameter (annulus_positive hr hR), Circle.exp_sub, hs, div_self']
    rfl
  have hm (x y : ℂ) : qParam (annulusPeriod r R) (x + y) =
      qParam (annulusPeriod r R) x * qParam (annulusPeriod r R) y := by
    rw [qParam, qParam, qParam, mul_add, add_div, Complex.exp_add]
  unfold annulusMap
  rw [hg, Complex.log_ofReal_mul (Real.exp_pos a) hx, Real.log_exp, hm, hq, one_mul]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
