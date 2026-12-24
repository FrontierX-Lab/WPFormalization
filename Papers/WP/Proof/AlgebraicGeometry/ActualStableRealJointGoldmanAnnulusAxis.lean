import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusSimple

/-! A holomorphic arclength chart of a normalized waist with its complex orientation. -/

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
open WP.V5.Local.Joint
variable {G : SurfaceGroup} {a : PSLAxis G} (s : CutSides a)

def axisPlane (z : ℂ) : ℍ := UpperHalfPlane.ofComplex (Complex.exp z * Complex.I)

theorem axisPlane_real (t : ℝ) : axisPlane (t : ℂ) = Axial.axis t := by
  have he : Complex.exp (t : ℂ) * Complex.I = (Axial.axis t : ℂ) := by
    rw [← Complex.ofReal_exp]
    apply Complex.ext <;> simp [Complex.exp_re]
  rw [axisPlane, he, UpperHalfPlane.ofComplex_apply]

theorem axisPlane_analytic :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω axisPlane 0 := by
  have ha : ContDiffAt ℂ ω (fun z => Complex.exp z * Complex.I) 0 := by fun_prop
  exact (UpperHalfPlane.contMDiffAt_ofComplex
    (by simp : 0 < (Complex.exp 0 * Complex.I).im)).comp 0 ha.contMDiffAt

theorem axisPlane_strip {z : ℂ} (hz : z ∈ ball (0 : ℂ) (π / 2)) :
    -π / 2 < z.im ∧ z.im < π / 2 ∧ (axisPlane z : ℂ) = Complex.exp z * Complex.I := by
  have hs := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  have hh : -π / 2 < z.im := by linarith only [hs.1]
  have hp : 0 < (Complex.exp z * Complex.I).im := by
    rw [Complex.mul_I_im, Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hs.1, hs.2⟩)
  exact ⟨hh, hs.2, congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hp)⟩

theorem axisPlane_injective : InjOn axisPlane (ball 0 (π / 2)) := by
  intro z hz w hw he
  obtain ⟨a₁, a₂, az⟩ := axisPlane_strip hz
  obtain ⟨b₁, b₂, bw⟩ := axisPlane_strip hw
  have hh := mul_right_cancel₀ Complex.I_ne_zero
    (az.symm.trans ((congrArg UpperHalfPlane.coe he).trans bw))
  have h := congrArg Complex.log hh
  rw [Complex.log_exp (by linarith [Real.pi_pos] : -π < z.im) (by linarith [Real.pi_pos]),
    Complex.log_exp (by linarith [Real.pi_pos] : -π < w.im) (by linarith [Real.pi_pos])] at h
  exact h

theorem axisPlane_orientation {z : ℂ} (hz : z ∈ ball (0 : ℂ) (π / 2)) :
    (0 < z.im → (axisPlane z).re < 0) ∧ (z.im < 0 → 0 < (axisPlane z).re) := by
  obtain ⟨a₁, a₂, az⟩ := axisPlane_strip hz
  change (0 < z.im → (axisPlane z : ℂ).re < 0) ∧ (z.im < 0 → 0 < (axisPlane z : ℂ).re)
  rw [az, Complex.mul_I_re, Complex.exp_im]
  constructor
  · intro h
    exact neg_neg_of_pos (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h
      (by linarith [Real.pi_pos])))
  intro h
  rw [← mul_neg, ← Real.sin_neg]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos]))

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
