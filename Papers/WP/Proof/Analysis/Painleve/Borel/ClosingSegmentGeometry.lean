import Papers.WP.Proof.Analysis.Painleve.Borel.SlitConeGeometry

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set

def rayDirectionMix (u v : ℂ) (t : ℝ) : ℂ := ((1-t:ℝ):ℂ)*u+(t:ℂ)*v

lemma rayDirectionMix_norm_le {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {t : ℝ} (ht : t∈Icc 0 1) : ‖rayDirectionMix u v t‖≤1 := by
  calc
    _ ≤ ‖((1-t:ℝ):ℂ)*u‖+‖(t:ℂ)*v‖ := norm_add_le _ _
    _ = 1 := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Complex.norm_of_nonneg ht.1, hu, hv]
      ring

lemma rayDirectionMix_signed_im_lower {u v : ℂ} {σ m t : ℝ}
    (hu : m≤σ*u.im) (hv : m≤σ*v.im) (ht : t∈Icc 0 1) :
    m≤σ*(rayDirectionMix u v t).im := by
  have h1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left hv ht.1
  simp only [rayDirectionMix, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  nlinarith

lemma rayDirectionMix_abs_im_lower {u v : ℂ} {σ m t : ℝ}
    (hσ : |σ|=1) (hu : m≤σ*u.im) (hv : m≤σ*v.im) (ht : t∈Icc 0 1) :
    m≤|(rayDirectionMix u v t).im| := by
  have he := rayDirectionMix_signed_im_lower hu hv ht
  apply he.trans
  simpa only [abs_mul, hσ, one_mul] using le_abs_self (σ*(rayDirectionMix u v t).im)

lemma rayDirectionMix_product_re (x u v : ℂ) (t : ℝ) :
    (x*rayDirectionMix u v t).re=(1-t)*(x*u).re+t*(x*v).re := by
  simp only [rayDirectionMix, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma rayDirectionMix_product_re_lower (x u v : ℂ) {t : ℝ} (ht : t∈Icc 0 1) :
    min (x*u).re (x*v).re≤(x*rayDirectionMix u v t).re := by
  rw [rayDirectionMix_product_re]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (x*u).re (x*v).re) (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (x*u).re (x*v).re) ht.1
  nlinarith

lemma closingSegment_eq_scaled_mix (u v : ℂ) (R t : ℝ) :
    (R:ℂ)*u+(t:ℂ)*((R:ℂ)*v-(R:ℂ)*u)=(R:ℂ)*rayDirectionMix u v t := by
  simp only [rayDirectionMix, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end WP.Analysis.PainleveBorel
