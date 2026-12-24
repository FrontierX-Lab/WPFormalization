import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCircle

/-! Lifting circles of arbitrary radius to rays in the developing plane. -/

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

theorem annulus_height (hr : 0 < r) (hd : r < d) (hR : d < R) :
    ∃ h : ℝ, 0 < h ∧ h < π ∧ R * Real.exp (-2 * π * h / annulusPeriod r R) = d := by
  have hp := hr.trans hd
  have hu := hp.trans hR
  have hs := Real.log_pos ((one_lt_div hp).mpr hR)
  have hl := Real.log_pos ((one_lt_div hr).mpr (hd.trans hR))
  have ht : Real.log (R / d) < Real.log (R / r) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hu hr hd)
  have ha := annulus_positive hr (hd.trans hR)
  refine ⟨π * Real.log (R / d) / Real.log (R / r), by positivity,
    (div_lt_iff₀ hl).mpr (mul_lt_mul_of_pos_left ht Real.pi_pos), ?_⟩
  have he : -2 * π * (π * Real.log (R / d) / Real.log (R / r)) /
      annulusPeriod r R = -Real.log (R / d) := by
    unfold annulusPeriod
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

def rayLog (L h t : ℝ) : ℂ := ↑(t * L / (2 * π)) + ↑h * Complex.I

def rayLift (L h : ℝ) (hh : 0 < h) (hk : h < π) (t : ℝ) : ℍ :=
  ⟨Complex.exp (rayLog L h t), by
    simp only [Complex.exp_im, rayLog, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hh hk)⟩

theorem ray_continuous (L : ℝ) (hh : 0 < h) (hk : h < π) : Continuous (rayLift L h hh hk) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun t => Complex.exp (rayLog L h t))
  unfold rayLog
  fun_prop

theorem ray_translate (L : ℝ) (hh : 0 < h) (hk : h < π) (s t : ℝ) :
    rayLift L h hh hk t = Axial.diagonal ((t - s) * L / (2 * π)) • rayLift L h hh hk s := by
  apply UpperHalfPlane.ext
  rw [diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  change Complex.exp (rayLog L h t) =
    (Real.exp ((t - s) * L / (2 * π)) : ℂ) * Complex.exp (rayLog L h s)
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold rayLog
  push_cast
  ring

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
