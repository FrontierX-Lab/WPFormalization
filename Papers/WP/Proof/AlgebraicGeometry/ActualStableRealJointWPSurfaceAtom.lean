import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGreenOff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGradientControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreLogarithmicArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafWeightTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionIntegral

/-! Normalize the atomic contribution of a logarithmic pole by a smooth radial truncation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open Physical.Holonomy.Goldman.Periods.Filling
open Plane

namespace Surface.Genus
variable {f g w : ℂ → ℝ} {z : ℂ} {r : ℝ}

theorem log_mass (hw : FibreIntegral.Test w) (hw' : w =ᶠ[𝓝 0] 1) :
    Integrable (fun z => logSquare z * dd w z) ∧
      (∫ z, logSquare z * dd w z) = -1 := by
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw'.eventuallyEq_nhds
  let a := fun z : ℂ => Radial.trunc R (‖z‖ ^ 2)
  have ha : ContDiff ℝ ∞ a := (Radial.trunc_smooth hR).comp (contDiff_id.norm_sq ℝ)
  have he : (fun z => logSquare z * dd w z) = fun z => a z * dd w z := by
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have hm : dd w z = 0 := by
        unfold dd
        rw [Relative.congr Radial.J (h hz)]
        have h' (b : ℂ) : dir b (1 : ℂ → ℝ) = 0 := by ext w; simp [dir]
        simp [hessian, h', dir]
      rw [hm, mul_zero, mul_zero]
    have h₁ : R < ‖z‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hz)
    have h₂ := pow_lt_pow_left₀ h₁ hR.le (by decide : 2 ≠ 0)
    rw [show a z = logSquare z from Radial.trunc_log hR (by linarith [sq_nonneg R])]
  have hdd : (fun z => w z * dd a z) = -Radial.kernel (Radial.cutoff hR) := by
    funext z
    have hc : -dd a z = Radial.kernel (Radial.cutoff hR) z := by
      rw [← Radial.zeroForm_coeff hR, Radial.zeroForm, ContinuousAlternatingMap.neg_apply]
      exact congrArg Neg.neg (dc_two Radial.J ha.contDiffAt 1 Complex.I).symm
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [show w z = 1 from (h hz).eq_of_nhds, one_mul, Pi.neg_apply, ← hc, neg_neg]
    have h₁ : R < ‖z‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hz)
    rw [Radial.outside _ h₁] at hc
    rw [Pi.neg_apply, Radial.outside _ h₁, neg_eq_zero.mp hc, mul_zero, neg_zero]
  obtain ⟨hi, hh⟩ := Radial.unit_mass (Radial.cutoff hR)
  have hd : Integrable (fun z => w z * dd a z) := hdd.symm ▸ hi.neg
  have hm := (mass_regular (f := a) (g := a)
    (Eventually.of_forall fun _ => ha.continuous.continuousAt)
    (Eventually.of_forall fun _ => ha.continuous.continuousAt)).1
  have hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ a y :=
    fun _ _ _ => Eventually.of_forall fun _ => ha.contDiffAt
  rw [he]
  refine ⟨(test_integrable hw hf hm).2, ?_⟩
  rw [← green_off hw hf hm hd, hdd]
  exact (integral_neg (Radial.kernel (Radial.cutoff hR))).trans (congrArg Neg.neg hh)

end Surface.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
