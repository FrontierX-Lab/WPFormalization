import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal Topology

namespace WP.Geometry.HyperbolicModel.CutoffSmoothing

/-- Positive imaginary part in the Euclidean model of the original plane. -/
abbrev upper : Set ℂ := UpperHalfPlane.upperHalfPlaneSet

/-- The same radial distance phase expressed in the original complex coordinates. -/
def radialPhase (z w : ℂ) : ℝ :=
  1 + ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im)

theorem radialPhase_eq_cosh (z w : ℍ) :
    radialPhase (z : ℂ) w = Real.cosh (dist z w) := by
  rw [UpperHalfPlane.cosh_dist, dist_eq_norm, Complex.sq_norm]
  simp only [radialPhase, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [pow_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]

theorem radialPhase_smooth : ContDiffOn ℝ ∞
    (fun p : ℂ × ℂ => radialPhase p.1 p.2) (upper ×ˢ upper) := by
  unfold radialPhase
  have hRe : ContDiff ℝ ∞ (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have hIm : ContDiff ℝ ∞ (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  have hZR := hRe.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ))
  have hWR := hRe.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ))
  have hZI := hIm.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ))
  have hWI := hIm.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ))
  apply contDiffOn_const.add
  apply ContDiffOn.div (((hZR.sub hWR).pow 2).add ((hZI.sub hWI).pow 2)).contDiffOn
    ((contDiff_const.mul hZI).mul hWI).contDiffOn
  intro p hp
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hp.1)) (ne_of_gt hp.2)

private def profile (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

private theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem profile_zero {x : ℝ} (h : 2 ≤ x) : profile x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem cosh_three_gt_two : 2 < Real.cosh 3 := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp (3 : ℝ), Real.exp_pos (-3 : ℝ)]

private def rawKernel (z w : ℍ) : ℝ := profile (Real.cosh (dist z w))

private theorem rawKernel_continuous (z : ℍ) : Continuous (rawKernel z) :=
  profile_smooth.continuous.comp (Real.continuous_cosh.comp (continuous_const.dist continuous_id))

private theorem rawKernel_support (z : ℍ) : tsupport (rawKernel z) ⊆ closedBall z 3 := by
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  by_contra hnot
  have hDist : 3 < dist z w := by
    simpa only [Metric.mem_closedBall, dist_comm, not_le] using hnot
  have hCosh : Real.cosh 3 ≤ Real.cosh (dist z w) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg dist_nonneg]
    exact hDist.le
  exact hw (profile_zero (cosh_three_gt_two.le.trans hCosh))

private theorem rawKernel_integrable (z : ℍ) : Integrable (rawKernel z) :=
  (rawKernel_continuous z).integrable_of_hasCompactSupport
    ((isCompact_closedBall z 3).of_isClosed_subset (isClosed_tsupport _) (rawKernel_support z))

private def mass : ℝ := ∫ w : ℍ, rawKernel UpperHalfPlane.I w

private theorem mass_pos : 0 < mass := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := UpperHalfPlane.I)
    (rawKernel_continuous _) (rawKernel_integrable _)
    (fun w => Real.smoothTransition.nonneg _)
  simp only [rawKernel, dist_self, Real.cosh_zero, profile, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.smoothTransition.one]
  exact one_ne_zero

/-- A nonnegative radial averaging kernel with the original hyperbolic volume normalization. -/
def kernel (z w : ℍ) : ℝ := mass⁻¹ * rawKernel z w

/-- The radial cutoff with the actual mass normalization included. -/
def normalizedProfile (x : ℝ) : ℝ := mass⁻¹ * profile x

theorem normalizedProfile_smooth : ContDiff ℝ ∞ normalizedProfile :=
  contDiff_const.mul profile_smooth

theorem normalizedProfile_zero {x : ℝ} (hx : 2 ≤ x) : normalizedProfile x = 0 := by
  simp [normalizedProfile, profile_zero hx]

/-- The exact same kernel in Euclidean coordinates, smooth in both interior variables. -/
def complexKernel (z w : ℂ) : ℝ := normalizedProfile (radialPhase z w)

theorem kernel_eq_complexKernel (z w : ℍ) : kernel z w = complexKernel (z : ℂ) w := by
  simp only [kernel, rawKernel, complexKernel, normalizedProfile, radialPhase_eq_cosh]

theorem complexKernel_smooth : ContDiffOn ℝ ∞
    (fun p : ℂ × ℂ => complexKernel p.1 p.2) (upper ×ˢ upper) :=
  normalizedProfile_smooth.comp_contDiffOn radialPhase_smooth

theorem kernel_nonneg (z w : ℍ) : 0 ≤ kernel z w :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (Real.smoothTransition.nonneg _)

theorem kernel_invariant (g : SL(2, ℝ)) (z w : ℍ) : kernel (g • z) (g • w) = kernel z w := by
  simp only [kernel, rawKernel, (isometry_smul ℍ g).dist_eq]

theorem kernel_support (z : ℍ) : tsupport (kernel z) ⊆ closedBall z 3 := by
  apply (closure_mono ?_).trans (rawKernel_support z)
  intro w hw hraw
  exact hw (by simp [kernel, hraw])

theorem kernel_integrable (z : ℍ) : Integrable (kernel z) :=
  (rawKernel_integrable z).const_mul _

theorem kernel_integral_eq_one (z : ℍ) : (∫ w : ℍ, kernel z w) = 1 := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  have hi : (∫ w : ℍ, kernel z w) = ∫ w : ℍ, kernel UpperHalfPlane.I w := by
    let v : (⊤ : Subgroup SL(2, ℝ)) := ⟨g, trivial⟩
    have hPres : MeasurePreserving (fun w : ℍ => g • w) volume volume :=
      OrbitSurface.measurePreserving_action (⊤ : Subgroup SL(2, ℝ)) v
    rw [← hPres.integral_comp (Homeomorph.smul g).measurableEmbedding (kernel z)]
    simp only [← hg, Function.comp_apply, kernel_invariant]
  rw [hi]
  rw [show (∫ w : ℍ, kernel UpperHalfPlane.I w) = mass⁻¹ * mass from
    integral_const_mul _ _]
  exact inv_mul_cancel₀ mass_pos.ne'

end WP.Geometry.HyperbolicModel.CutoffSmoothing
