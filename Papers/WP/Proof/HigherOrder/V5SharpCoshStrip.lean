import Papers.WP.Proof.HigherOrder.V5SlitGreenNumericalGeometry
import Math.Analysis.SlitDiskComparison

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Complex
open Complex.HadamardThreeLines

lemma sharp_cosh_strip_bound (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) 1) :
    ‖Complex.cosh ((Real.log (4+Real.sqrt 15):ℝ)*z)‖ ≤ 4 := by
  let A : ℝ := Real.log (4+Real.sqrt 15)
  have hRp : 0 < 4+Real.sqrt 15 := by positivity
  have hA : 0 < A := Real.log_pos (by have ht:=Real.sqrt_nonneg 15;linarith)
  have hcosh : Real.cosh A=4 := by
    dsimp only [A]
    rw [Real.cosh_eq,Real.exp_log hRp,Real.exp_neg,Real.exp_log hRp]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
    field_simp
    nlinarith
  have hre : (((A:ℝ):ℂ)*z).re=A*z.re := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change ‖Complex.cosh ((A:ℂ)*z)‖ ≤ 4
  rw [Complex.cosh,norm_div,Complex.norm_ofNat]
  calc
    _ ≤ (‖Complex.exp ((A:ℂ)*z)‖+‖Complex.exp (-((A:ℂ)*z))‖)/2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = Real.cosh (((A:ℂ)*z).re) := by rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Real.cosh_eq]
    _ ≤ Real.cosh A := Real.cosh_le_cosh.mpr (by
      rw [hre,abs_of_nonneg (mul_nonneg hA.le hz.1),abs_of_pos hA]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 hA.le)
    _ = 4 := hcosh

lemma sharp_cosh_strip_left (z : ℂ) (hz : z.re=0) :
    ∃ t:ℝ,t ∈ Icc (-1:ℝ) 1 ∧
      Complex.cosh ((Real.log (4+Real.sqrt 15):ℝ)*z)=(t:ℂ) := by
  have hze : z=(z.im:ℂ)*Complex.I := by apply Complex.ext <;>simp [hz]
  rw [hze,←mul_assoc,←Complex.ofReal_mul,Complex.cosh_mul_I,←Complex.ofReal_cos]
  exact ⟨Real.cos (Real.log (4+Real.sqrt 15)*z.im),⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,rfl⟩

lemma sharp_cosh_strip_preimage (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ∃ z:ℂ,z.re ∈ Icc (0:ℝ) (1/2) ∧
      Complex.cosh ((Real.log (4+Real.sqrt 15):ℝ)*z)=w := by
  let v : ℂ := Complex.sqrt (w^2-1)
  have hv : v^2=w^2-1 := slit_principal_sqrt_square _
  have hvnorm : ‖v‖ ≤ Real.sqrt 2 := by
    have hs : ‖v‖^2=‖w^2-1‖ := by rw [←norm_pow,hv]
    have ht : ‖w^2-1‖ ≤ 2 := by
      have he := norm_sub_le (w^2) 1
      rw [norm_pow,norm_one] at he
      nlinarith only [he,hw,norm_nonneg w]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2,norm_nonneg v]
  have hp : (w+v)*(w-v)=1 := slit_reciprocal_roots w
  have hnp : ‖w+v‖*‖w-v‖=1 := by rw [←norm_mul,hp,norm_one]
  have hchoice : ∃ u:ℂ,1 ≤ ‖u‖ ∧ ‖u‖ ≤ 1+Real.sqrt 2 ∧ u+u⁻¹=2*w := by
    have hplus : ‖w+v‖ ≤ 1+Real.sqrt 2 := (norm_add_le _ _).trans (add_le_add hw hvnorm)
    have hminus : ‖w-v‖ ≤ 1+Real.sqrt 2 := (norm_sub_le _ _).trans (add_le_add hw hvnorm)
    by_cases hb : 1 ≤ ‖w+v‖
    · have hn : w+v≠0 := norm_pos_iff.mp (zero_lt_one.trans_le hb)
      have hi : (w+v)⁻¹=w-v := by apply mul_left_cancel₀ hn;rw [mul_inv_cancel₀ hn,hp]
      exact ⟨w+v,hb,hplus,by rw [hi];ring⟩
    · have hb' : 1 ≤ ‖w-v‖ := by
        by_contra hn
        nlinarith [not_le.mp hb,not_le.mp hn,norm_nonneg (w+v),norm_nonneg (w-v)]
      have hn : w-v≠0 := norm_pos_iff.mp (zero_lt_one.trans_le hb')
      have hi : (w-v)⁻¹=w+v := by apply mul_left_cancel₀ hn;rw [mul_inv_cancel₀ hn,mul_comm (w-v),hp]
      exact ⟨w-v,hb',hminus,by rw [hi];ring⟩
  obtain ⟨u,hu1,huUp,hue⟩ := hchoice
  have hun : u≠0 := norm_pos_iff.mp (zero_lt_one.trans_le hu1)
  let A : ℝ := Real.log (4+Real.sqrt 15)
  have hA : 0 < A := Real.log_pos (by have ht:=Real.sqrt_nonneg 15;linarith)
  let z : ℂ := Complex.log u/(A:ℂ)
  have hAz : (A:ℂ)*z=Complex.log u := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hA.ne')]
  have hzr : z.re=Real.log ‖u‖/A := by simp only [z,Complex.div_ofReal_re,Complex.log_re]
  have hratio : Real.log (1+Real.sqrt 2)/A < 1/2 := slit_green_three_geometries.2.2.1
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · rw [hzr]
    exact div_nonneg (Real.log_nonneg hu1) hA.le
  · rw [hzr]
    exact (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hu1) huUp) hA.le).trans hratio.le
  · change Complex.cosh ((A:ℂ)*z)=w
    rw [hAz,Complex.cosh,Complex.exp_log hun,Complex.exp_neg,Complex.exp_log hun,hue]
    ring

end WP.HigherOrder.V5
