import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.ContourChoice
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Genuine finite central-segment deformation. Only the ORIGINAL finite
rectangle is moved; no growth bound on H in an infinite strip is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent ModelCauchy ModelZeta ZetaSplit
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology Interval

def hContourKernel (b : HuangBump) (Z : Waist → ℂ → ℂ) (S v : ℝ) (z : ℂ) : ℂ :=
  sourceMultiplierF b z/((v : ℂ)-sourceMultiplierF b z)*splitRemainder Z S z

lemma actual_source_strip_norm (b : HuangBump) (sigma0 sigma : ℝ) (h0 : 1/2 ≤ sigma0)
    (z : ℂ) (hz : z.re ∈ Icc sigma0 sigma) :
    ‖sourceMultiplierF b z‖ ≤ (sourceMultiplierF b (sigma : ℂ)).re := by
  have hh := (actual_source_multiplier_vertical_bound b z.re).2.2.2 (-z.im)
  have he : ((z.re : ℂ)-Complex.I*((-z.im : ℝ) : ℂ))=z := by
    apply Complex.ext <;> simp
  rw [he] at hh
  exact hh.trans (source_multiplier_monotone b z.re sigma (h0.trans hz.1) hz.2)

lemma h_contour_kernel_differentiableOn_rectangle (b : HuangBump) (Z : Waist → ℂ → ℂ)
    (S a sigma0 sigma v R : ℝ) (ha : a < sigma0) (h0 : 1/2 ≤ sigma0)
    (hv : (sourceMultiplierF b (sigma : ℂ)).re < v)
    (hH : AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a)) :
    DifferentiableOn ℂ (hContourKernel b Z S v)
      ((Icc sigma0 sigma) ×ℂ (Icc (-R) R)) := by
  have hF : DifferentiableOn ℂ (sourceMultiplierF b)
      ((Icc sigma0 sigma) ×ℂ (Icc (-R) R)) := by
    intro z _hz
    exact (source_multiplier_entire b z (mem_univ _)).differentiableAt.differentiableWithinAt
  have hv0 : 0 < v := lt_of_le_of_lt (actual_source_multiplier_vertical_bound b sigma).1 hv
  have hne (z : ℂ) (hz : z ∈ (Icc sigma0 sigma) ×ℂ (Icc (-R) R)) :
      (v : ℂ)-sourceMultiplierF b z ≠ 0 := by
    intro he
    have hzf : sourceMultiplierF b z=(v : ℂ) := (sub_eq_zero.mp he).symm
    have hh := actual_source_strip_norm b sigma0 sigma h0 z hz.1
    rw [hzf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0] at hh
    exact not_le_of_gt hv hh
  have hconst : DifferentiableOn ℂ (fun _ : ℂ => (v : ℂ))
      ((Icc sigma0 sigma) ×ℂ (Icc (-R) R)) := (differentiable_const (v : ℂ)).differentiableOn
  have hdiv := hF.div (hconst.sub hF) hne
  have hH' : DifferentiableOn ℂ (splitRemainder Z S)
      ((Icc sigma0 sigma) ×ℂ (Icc (-R) R)) := by
    intro z hz
    exact (hH z (by change a<z.re; linarith [hz.1.1])).differentiableAt.differentiableWithinAt
  unfold hContourKernel
  exact hdiv.fun_mul hH'

/-- The exact four original finite sides, with their correct orientations.
This is a direct OWN application of Mathlib Cauchy--Goursat to actual F,H. -/
theorem actual_finite_h_deformation (b : HuangBump) (Z : Waist → ℂ → ℂ)
    (S a sigma0 sigma v R : ℝ) (ha : a < sigma0) (h0 : 1/2 ≤ sigma0)
    (h0s : sigma0 ≤ sigma) (hR : 0 ≤ R)
    (hv : (sourceMultiplierF b (sigma : ℂ)).re < v)
    (hH : AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a)) :
    (∫ x : ℝ in sigma0..sigma, hContourKernel b Z S v ((x : ℂ)+(-R : ℝ)*Complex.I)) -
    (∫ x : ℝ in sigma0..sigma, hContourKernel b Z S v ((x : ℂ)+(R : ℂ)*Complex.I)) +
      Complex.I*(∫ y : ℝ in (-R)..R, hContourKernel b Z S v ((sigma : ℂ)+(y : ℂ)*Complex.I)) -
      Complex.I*(∫ y : ℝ in (-R)..R, hContourKernel b Z S v ((sigma0 : ℂ)+(y : ℂ)*Complex.I)) = 0 := by
  have hd := h_contour_kernel_differentiableOn_rectangle b Z S a sigma0 sigma v R ha h0 hv hH
  have hdr : DifferentiableOn ℂ (hContourKernel b Z S v)
      ([[((⟨sigma0,-R⟩ : ℂ)).re, ((⟨sigma,R⟩ : ℂ)).re]] ×ℂ
       [[((⟨sigma0,-R⟩ : ℂ)).im, ((⟨sigma,R⟩ : ℂ)).im]]) := by
    change DifferentiableOn ℂ (hContourKernel b Z S v) ([[sigma0,sigma]] ×ℂ [[-R,R]])
    rw [uIcc_of_le h0s, uIcc_of_le (by linarith : -R≤R)]
    exact hd
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (hContourKernel b Z S v) (⟨sigma0,-R⟩ : ℂ) (⟨sigma,R⟩ : ℂ) hdr
  simpa only [smul_eq_mul] using hh

end WP.V5.Spectral.FiniteCauchy
