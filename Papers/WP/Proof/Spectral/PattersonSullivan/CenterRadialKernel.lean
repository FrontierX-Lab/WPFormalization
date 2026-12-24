import Papers.WP.Proof.Spectral.PattersonSullivan.CoshRadialKernel
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ConformalLaplacian

/-! The exact translation and positive dilation to a general Poincaré
center, with the literal positive Laplacian in the same coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Filter Set InnerProductSpace
open scoped UpperHalfPlane Topology Laplacian

namespace WP.V5.Spectral.PattersonSullivan
open WP.V5.Stage1.MarkedQuotientTransport

def centerNormalize (p : ℍ) (z : ℂ) : ℂ :=
  ((p.im:ℂ)⁻¹) * (z-(p.re:ℂ))

theorem centerNormalize_re (p : ℍ) (z : ℂ) :
    (centerNormalize p z).re = (z.re-p.re)/p.im := by
  unfold centerNormalize
  rw [← Complex.ofReal_inv,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,mul_comm,zero_mul,sub_zero,div_eq_mul_inv]

theorem centerNormalize_im (p : ℍ) (z : ℂ) :
    (centerNormalize p z).im = z.im/p.im := by
  unfold centerNormalize
  rw [← Complex.ofReal_inv,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,mul_comm,zero_mul,sub_zero,add_zero,div_eq_mul_inv]

theorem centerNormalize_mem (p : ℍ) {z : ℂ} (hz : 0 < z.im) : 0 < (centerNormalize p z).im := by
  rw [centerNormalize_im]
  exact div_pos hz p.im_pos

theorem coshRadius_centerNormalize (p z : ℍ) :
    coshRadius (centerNormalize p z) = Real.cosh (dist p z) := by
  rw [dist_comm,UpperHalfPlane.cosh_dist']
  unfold coshRadius
  rw [centerNormalize_re,centerNormalize_im]
  simp only [UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  field_simp [p.im_pos.ne',z.im_pos.ne']
  ring

theorem contDiffAt_coshRadius {z : ℂ} (hz : 0 < z.im) (n : ℕ∞) :
    ContDiffAt ℝ n coshRadius z := by
  have hZ : 2*z.im ≠ 0 := mul_ne_zero (by norm_num) hz.ne'
  unfold coshRadius
  have hr : ContDiffAt ℝ n Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ n Complex.im z := Complex.imCLM.contDiff.contDiffAt
  exact (((hr.pow 2).add contDiffAt_const).div (contDiffAt_const.mul hi) hZ).add (hi.div_const 2)

theorem contDiffAt_coshPoincareKernel (s : ℝ) {z : ℂ} (hz : 0 < z.im) (n : ℕ∞) :
    ContDiffAt ℝ n (coshPoincareKernel s) z :=
  (Real.contDiffAt_rpow_const_of_ne (coshRadius_pos hz).ne').comp z (contDiffAt_coshRadius hz n)

def centeredKernel (p : ℍ) (s : ℝ) (z : ℂ) : ℝ := coshPoincareKernel s (centerNormalize p z)

theorem centeredKernel_eq (p z : ℍ) (s : ℝ) :
    centeredKernel p s z = (Real.cosh (dist p z))^(-s) := by
  rw [centeredKernel,coshPoincareKernel,coshRadius_centerNormalize]

theorem centeredKernel_comparison {s : ℝ} (hs : 0 ≤ s) (p z : ℍ) :
    Real.exp (-s*dist p z) ≤ centeredKernel p s z ∧
      centeredKernel p s z ≤ (2:ℝ)^s * Real.exp (-s*dist p z) := by
  let w : ℍ := ⟨centerNormalize p z,centerNormalize_mem p z.im_pos⟩
  have hw : Real.cosh (dist UpperHalfPlane.I w) = Real.cosh (dist p z) :=
    (coshRadius_eq w).symm.trans (coshRadius_centerNormalize p z)
  have hDist : dist UpperHalfPlane.I w = dist p z :=
    Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg hw
  have h := coshPoincareKernel_comparison hs w
  rwa [hDist] at h

theorem analyticAt_centerNormalize (p : ℍ) (z : ℂ) :
    AnalyticAt ℂ (centerNormalize p) z := by
  unfold centerNormalize
  exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)

theorem deriv_centerNormalize (p : ℍ) (z : ℂ) : deriv (centerNormalize p) z = (p.im:ℂ)⁻¹ := by
  unfold centerNormalize
  simpa only [id_eq,mul_one] using ((hasDerivAt_id z).sub_const (p.re:ℂ)).const_mul ((p.im:ℂ)⁻¹) |>.deriv

/-- Pointwise physical Green supersolution expression at an arbitrary
actual center. The exact y² and the complex Laplacian are those of ActualPDE. -/
theorem positiveLaplacian_centeredKernel (p : ℍ) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    -((z.im^2:ℝ):ℂ) * Δ (fun w => (centeredKernel p s w : ℂ)) z =
      (s*(1-s):ℝ) • (centeredKernel p s z : ℂ) +
        (s*(s+1):ℝ) • (centeredKernel p (s+2) z : ℂ) := by
  let F : ℂ → ℂ := Complex.ofRealCLM ∘ coshPoincareKernel s
  let T := centerNormalize p
  have hPos : 0 < (T z).im := centerNormalize_mem p hz
  have hReal : ContDiffAt ℝ 2 (coshPoincareKernel s) (T z) := contDiffAt_coshPoincareKernel s hPos 2
  have hF : ContDiffAt ℝ 2 F (T z) := Complex.ofRealCLM.contDiff.contDiffAt.comp (T z) hReal
  have hz₂ : z.im ≠ 0 := hz.ne'
  have hp₂ : p.im ≠ 0 := p.im_pos.ne'
  have hScale : z.im^2 * Complex.normSq (deriv T z) = (T z).im^2 := by
    rw [deriv_centerNormalize,centerNormalize_im,← Complex.ofReal_inv,Complex.normSq_ofReal]
    field_simp [hp₂]
  have hComm : Δ F (T z) = (Δ (coshPoincareKernel s) (T z) : ℂ) :=
    hReal.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  change -((z.im^2:ℝ):ℂ) * Δ (F ∘ T) z = _
  rw [laplacian_comp_analytic F T z hF (analyticAt_centerNormalize p z),hComm]
  have hKernel := positiveLaplacian_coshPoincareKernel s hPos
  have hEq : coshRadius (T z)^(-s-2) = centeredKernel p (s+2) z := by
    change coshRadius (T z)^(-s-2) = coshRadius (T z)^(-(s+2))
    congr 1
    ring
  rw [hEq] at hKernel
  calc
    _ = ((-(z.im^2 * Complex.normSq (deriv T z)) * Δ (coshPoincareKernel s) (T z) : ℝ) : ℂ) := by
      simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg]
      ring
    _ = _ := by
      rw [hScale,hKernel]
      simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,centeredKernel,T]

#print axioms positiveLaplacian_centeredKernel
#print axioms centeredKernel_comparison

end WP.V5.Spectral.PattersonSullivan
