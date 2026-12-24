import Math.Geometry.PoincareAreaBasic
import Math.Geometry.HyperbolicCayley
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal
open MeasureTheory Set Metric
namespace WP.Geometry.HyperbolicArea
open WP.Geometry.HyperbolicBoundary

lemma tanh_lt_tanh_iff (x y:ℝ) : Real.tanh x<Real.tanh y ↔ x<y := by
  simpa only [Real.artanh_tanh] using (Real.artanh_lt_artanh_iff
    (x:=Real.tanh x) (y:=Real.tanh y)
    ⟨Real.neg_one_lt_tanh x,Real.tanh_lt_one x⟩
    ⟨Real.neg_one_lt_tanh y,Real.tanh_lt_one y⟩).symm

theorem norm_cayley_eq_tanh (z:ℍ) :
    ‖cayley z‖=Real.tanh (dist z UpperHalfPlane.I/2) := by
  rw [UpperHalfPlane.tanh_half_dist]
  simp [cayley,dist_eq_norm]

theorem mem_ball_I_iff_norm_cayley_lt (z:ℍ) (r:ℝ) :
    z∈Metric.ball UpperHalfPlane.I r ↔ ‖cayley z‖<Real.tanh (r/2) := by
  rw [Metric.mem_ball,norm_cayley_eq_tanh,tanh_lt_tanh_iff]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).symm

theorem inverseCayley_image_ball (r:ℝ) :
    inverseCayley '' Metric.ball (0:ℂ) (Real.tanh (r/2)) =
      UpperHalfPlane.coe '' Metric.ball UpperHalfPlane.I r := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hw' : ‖w‖<Real.tanh (r/2) := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    let w' : Metric.ball (0:ℂ) 1 := ⟨w, by
      simpa only [Metric.mem_ball,dist_zero_right] using hw'.trans (Real.tanh_lt_one (r/2))⟩
    refine ⟨cayleyHomeomorph.symm w',?_,rfl⟩
    apply (mem_ball_I_iff_norm_cayley_lt _ r).mpr
    have he : cayley (cayleyHomeomorph.symm w')=w :=
      congrArg Subtype.val (cayleyHomeomorph.apply_symm_apply w')
    rwa [he]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨cayley w,?_,?_⟩
    · simpa only [Metric.mem_ball,dist_zero_right] using
        (mem_ball_I_iff_norm_cayley_lt w r).mp hw
    · exact congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply w)

theorem hasDerivAt_inverseCayley (w:ℂ) (hw:1-w≠0) :
    HasDerivAt inverseCayley (2*Complex.I/(1-w)^2) w := by
  have h := (((hasDerivAt_id w).const_add 1).const_mul Complex.I).div
    ((hasDerivAt_const w 1).sub (hasDerivAt_id w)) hw
  convert h using 1
  · rfl
  · dsimp
    ring

def inverseCayleyFDeriv (w:ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (2*Complex.I/(1-w)^2)).restrictScalars ℝ

theorem hasFDerivAt_inverseCayley (w:ℂ) (hw:1-w≠0) :
    HasFDerivAt inverseCayley (inverseCayleyFDeriv w) w :=
  (hasDerivAt_inverseCayley w hw).hasFDerivAt.restrictScalars ℝ

theorem det_inverseCayleyFDeriv (w:ℂ) :
    (inverseCayleyFDeriv w).det=4/‖1-w‖^4 := by
  simp [inverseCayleyFDeriv,ContinuousLinearMap.det,LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq,norm_pow]
  ring

lemma density_eq_ofReal (z:ℂ) :
    (↑((1/‖z.im‖₊:ℝ≥0)^2):ℝ≥0∞)=ENNReal.ofReal (1/z.im^2) := by
  rw [←ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [sq_abs]

theorem inverseCayley_density_jacobian (w:ℂ) (hw:‖w‖<1) :
    |(inverseCayleyFDeriv w).det| *(1/(inverseCayley w).im^2)=4/(1-‖w‖^2)^2 := by
  have hn := one_sub_ne_zero_of_norm_lt_one w hw
  have hp : 0<1-‖w‖^2 := by nlinarith [norm_nonneg w]
  rw [det_inverseCayleyFDeriv,abs_of_nonneg (by positivity),inverseCayley_im,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hn, ne_of_gt hp]


theorem inverseCayley_injOn_ball (R:ℝ) (hR:R≤1) :
    Set.InjOn inverseCayley (Metric.ball (0:ℂ) R) := by
  intro z hz w hw he
  have hz' : z∈Metric.ball (0:ℂ) 1 := Metric.ball_subset_ball hR hz
  have hw' : w∈Metric.ball (0:ℂ) 1 := Metric.ball_subset_ball hR hw
  have hH : cayleyHomeomorph.symm ⟨z,hz'⟩=cayleyHomeomorph.symm ⟨w,hw'⟩ :=
    UpperHalfPlane.ext he
  exact congrArg Subtype.val (cayleyHomeomorph.symm.injective hH)

/-- Actual change of variables for the existing Poincare measure: the
derivative determinant cancels the denominator in the imaginary part. -/
theorem volume_ball_I_eq_lintegral_disk (r:ℝ) :
    volume (Metric.ball UpperHalfPlane.I r)=
      ∫⁻w:ℂ in Metric.ball 0 (Real.tanh (r/2)), ENNReal.ofReal (4/(1-‖w‖^2)^2) := by
  rw [UpperHalfPlane.volume_eq_lintegral,←inverseCayley_image_ball]
  have hnorm (w:ℂ) (hw:w∈Metric.ball (0:ℂ) (Real.tanh (r/2))) : ‖w‖<1 :=
by
    have h : ‖w‖ < Real.tanh (r/2) := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    exact h.trans (Real.tanh_lt_one (r/2))
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    (fun w hw => (hasFDerivAt_inverseCayley w (one_sub_ne_zero_of_norm_lt_one w (hnorm w hw))).hasFDerivWithinAt)
    (inverseCayley_injOn_ball _ (Real.tanh_lt_one (r/2)).le)
    (fun z:ℂ => (↑((1/‖z.im‖₊:ℝ≥0)^2):ℝ≥0∞))
  rw [h]
  apply setLIntegral_congr_fun measurableSet_ball
  intro w hw
  dsimp only
  rw [density_eq_ofReal,←ENNReal.ofReal_mul (abs_nonneg _),inverseCayley_density_jacobian w (hnorm w hw)]

end WP.Geometry.HyperbolicArea
