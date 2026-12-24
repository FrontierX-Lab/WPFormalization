import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinCauchy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistShellLimit

/-! Punctured Stokes with one simple pole and a square-integrable remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)


namespace Puncture
open MeasureTheory Set Metric
open scoped Real

open ComplexEtale.Pieces.Moving
variable {w : ℂ → ℝ} {f : ℂ → ℂ}

theorem spin_pole_im (hw : FibreIntegral.Test w) (c : ℂ) :
    (∫ z, (dz (D₀) (asComplex w) z * (c / z)).im) = -π * (w 0 * c.im) := by
  have ht : (∫ z, (dz (D₀) (asComplex w) z * (c / z)).im) =
      (∫ z, dz (D₀) (asComplex w) z * (c / z)).im := integral_im (spin_kernel_int hw c)
  rw [ht,spin_cauchy hw c]
  simp [Complex.mul_im,asComplex,mul_assoc]

theorem spin_stokes (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → SmoothAt f z)
    (hi : Integrable (fun z => w z * (dz (D₀) f z).im)) (c : ℂ)
    (hc : ∃ r > 0, IntegrableOn (fun z => ‖f z - c / z‖ ^ 2) (ball 0 r)) :
    Integrable (fun z => (dz (D₀) (asComplex w) z * f z).im) ∧
      (∫ z, w z * (dz (D₀) f z).im) =
        -(∫ z, (dz (D₀) (asComplex w) z * f z).im) - π * (w 0 * c.im) := by
  let g := fun z => f z - c / z
  have ha (z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ (fun y => c / y) z :=
    analyticAt_const.div analyticAt_id hz
  have hg (z : ℂ) (h : z ∈ tsupport w) (hz : z ≠ 0) : SmoothAt g z :=
    (hf z h hz).sub ((ha z hz).contDiffAt.restrict_scalars ℝ)
  have he : (fun z => w z * (dz (D₀) f z).im) =ᵐ[volume]
      (fun z => w z * (dz (D₀) g z).im) := by
    filter_upwards [no_origin] with z hz
    by_cases h : z ∈ tsupport w
    · change _ = w z * (dz (D₀) (f - fun y => c / y) z).im
      rw [dz_sub _ (hf z h hz) ((ha z hz).contDiffAt.restrict_scalars ℝ),
        anti_hol_zero (ha z hz),sub_zero]
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
  obtain ⟨hj,ht⟩ := shield_dz_limit hw hg hc
  have h := tendsto_nhds_unique ht (spin_shield_limit hw hg (hi.congr he))
  rw [← integral_congr_ae he] at h
  have hh : Integrable (fun z => (dz (D₀) (asComplex w) z * (c / z)).im) :=
    (spin_kernel_int hw c).im
  have hq : (fun z => (dz (D₀) (asComplex w) z * f z).im) =
      fun z => (dz (D₀) (asComplex w) z * g z).im +
        (dz (D₀) (asComplex w) z * (c / z)).im := by
    funext z
    rw [← Complex.add_im,← mul_add]
    simp [g]
  rw [hq,integral_add hj hh,h,spin_pole_im hw]
  exact ⟨hj.add hh,by ring⟩

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
