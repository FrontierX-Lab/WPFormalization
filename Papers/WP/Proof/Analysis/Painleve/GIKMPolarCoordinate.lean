import Papers.WP.Proof.Analysis.Painleve.FullLaplaceDomain
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceSectorAngles

noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Set Complex PainleveBorel
open WP.External.PainleveAnalytic

noncomputable def inversePolar (t φ : ℝ) : ℂ :=
  (PainleveRotatedNative.action:ℂ)*
    Complex.exp ((5/4:ℂ)*((Real.log t:ℂ)+Complex.I*(φ:ℂ)))

lemma inversePolar_eq_ray (t φ : ℝ) (ht : 0<t) :
    inversePolar t φ=ray (5*φ/4) (PainleveRotatedNative.action*Real.rpow t (5/4:ℝ)) := by
  unfold inversePolar ray
  rw [show (5/4:ℂ)*((Real.log t:ℂ)+Complex.I*(φ:ℂ))=
    ((Real.log t*(5/4:ℝ):ℝ):ℂ)+Complex.I*((5*φ/4:ℝ):ℂ) by push_cast; ring]
  simp only [Real.rpow_eq_pow]
  rw [Complex.exp_add,←Complex.ofReal_exp,Real.rpow_def_of_pos ht]
  push_cast
  ring

lemma quarterBranch_inversePolar_log (t φ : ℝ)
    (hlo : -6*Real.pi/5<φ) (hhi : φ<2*Real.pi/5) :
    Complex.log (Complex.exp quarterBranch*inversePolar t φ/(PainleveRotatedNative.action:ℂ))=
      quarterBranch+(5/4:ℂ)*((Real.log t:ℂ)+Complex.I*(φ:ℂ)) := by
  have ha : (PainleveRotatedNative.action:ℂ)≠0 := Complex.ofReal_ne_zero.mpr PainleveRotatedNative.action_pos.ne'
  have he : Complex.exp quarterBranch*inversePolar t φ/(PainleveRotatedNative.action:ℂ)=
      Complex.exp (quarterBranch+(5/4:ℂ)*((Real.log t:ℂ)+Complex.I*(φ:ℂ))) := by
    rw [Complex.exp_add]
    unfold inversePolar
    field_simp [ha]
  rw [he]
  apply Complex.log_exp
  · simp only [quarterBranch,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.div_re,Complex.div_im,Complex.re_ofNat,Complex.im_ofNat]
    norm_num
    linarith
  · simp only [quarterBranch,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.div_re,Complex.div_im,Complex.re_ofNat,Complex.im_ofNat]
    norm_num
    linarith

lemma fifthRoot_inversePolar (t φ : ℝ)
    (hlo : -6*Real.pi/5<φ) (hhi : φ<2*Real.pi/5) :
    PainleveRotatedNative.fifthRoot quarterBranch (inversePolar t φ)=
      Complex.exp (((Real.log t:ℂ)+Complex.I*(φ:ℂ))/4) := by
  unfold PainleveRotatedNative.fifthRoot
  rw [quarterBranch_inversePolar_log t φ hlo hhi]
  congr 1
  ring

/-- The exact full GIKM polar interval, with its original angle rather than
its reduction modulo 2π, is represented by the actual rotated coordinate. -/
lemma coordinate_inversePolar (t φ : ℝ) (ht : 0<t)
    (hlo : -6*Real.pi/5<φ) (hhi : φ<2*Real.pi/5) :
    PainleveRotatedNative.coordinate quarterBranch (inversePolar t φ)=ray φ t := by
  unfold PainleveRotatedNative.coordinate
  rw [fifthRoot_inversePolar t φ hlo hhi,←Complex.exp_nat_mul]
  norm_num
  rw [show (4:ℂ)*(((Real.log t:ℂ)+Complex.I*(φ:ℂ))/4)=
    (Real.log t:ℂ)+Complex.I*(φ:ℂ) by ring,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log ht]
  rfl

end WP.Analysis.PainleveGIKMActual
