import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourArc

/-! The upper-energy straight-line branch and actual endpoint matching to
the explicit lower arc. Matching is proved by square identities and signs. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def lowerLineRoot (s z : ℂ) : ℂ := -sqrt (nativeCubic (lowerLineCoordinate z) s)

lemma lowerSqrt_square (z : ℂ) : sqrt z ^ 2 = z :=
  Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)

lemma lowerSqrt_re_nonneg (z : ℂ) : 0 ≤ (sqrt z).re := by
  change 0 ≤ (z ^ (2⁻¹ : ℂ)).re
  rw [Complex.cpow_inv_two_re]
  positivity

lemma lowerSqrt_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (sqrt z).re := by
  change 0 < (z ^ (2⁻¹ : ℂ)).re
  rw [Complex.cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  linarith [norm_nonneg z]

lemma lowerSqrt_product_im (z : ℂ) : 2 * (sqrt z).re * (sqrt z).im = z.im := by
  have hh := congrArg Complex.im (lowerSqrt_square z)
  norm_num [pow_two, Complex.mul_im] at hh
  linear_combination hh

lemma lowerSqrt_im_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (sqrt z).im := by
  have hr := lowerSqrt_re_nonneg z
  have he := lowerSqrt_product_im z
  by_contra hb
  have hb' : (sqrt z).im ≤ 0 := le_of_not_gt hb
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hb']

lemma lowerSqrt_re_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (sqrt z).re := by
  have hr := lowerSqrt_re_nonneg z
  have he := lowerSqrt_product_im z
  by_contra hb
  have hb' : (sqrt z).re = 0 := le_antisymm (le_of_not_gt hb) hr
  rw [hb', mul_zero, zero_mul] at he
  linarith

lemma lowerLineRoot_square (s : ℂ) (t : ℝ) :
    lowerLineRoot s (t : ℂ) ^ 2 = nativeCubic (lowerLineCoordinate (t : ℂ)) s := by
  rw [lowerLineRoot, neg_sq, lowerSqrt_square]

lemma lowerLineRoot_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    lowerLineRoot s (t : ℂ) ≠ 0 := by
  intro he
  have hh := lowerLineRoot_square s t
  rw [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  exact lowerLine_cubic_ne_zero hs t hh.symm

lemma lowerLineRoot_real_analytic {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    AnalyticAt ℂ (lowerLineRoot s) (t : ℂ) := by
  have hF : AnalyticAt ℂ (fun z => nativeCubic (lowerLineCoordinate z) s) (t : ℂ) := by
    unfold nativeCubic lowerLineCoordinate
    fun_prop
  have hsl : nativeCubic (lowerLineCoordinate (t : ℂ)) s ∈ slitPlane :=
    Or.inr (by rw [lowerLine_cubic_im]; exact hs.1.ne')
  exact ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hsl).comp
    (f := fun z => nativeCubic (lowerLineCoordinate z) s) hF).neg

lemma lowerLineRoot_real_continuous {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Continuous (fun t : ℝ => lowerLineRoot s (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (lowerLineRoot_real_analytic hs t).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma lowerLineRoot_im_neg {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    (lowerLineRoot s (t : ℂ)).im < 0 := by
  unfold lowerLineRoot
  rw [Complex.neg_im]
  exact neg_neg_of_pos (lowerSqrt_im_pos_of_im_pos (by rw [lowerLine_cubic_im]; exact hs.1))

lemma lowerLineRoot_re_neg {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    (lowerLineRoot s (t : ℂ)).re < 0 := by
  unfold lowerLineRoot
  rw [Complex.neg_re]
  exact neg_neg_of_pos (lowerSqrt_re_pos_of_im_pos (by rw [lowerLine_cubic_im]; exact hs.1))

lemma lowerArcRoot_zero_re_neg {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (lowerArcRoot s 0).re < 0 := by
  have hc : lowerArcReferenceRoot 0 = ((-2 / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [lowerArcReferenceRoot_endpoints.1]
    push_cast
    rfl
  have hr := lowerSqrt_re_pos_of_re_pos
    (lt_trans (by norm_num) (lowerArcRatio_real_lower hs 0))
  norm_num only [Complex.ofReal_zero] at hr
  rw [lowerArcRoot, hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num))) hr

lemma lowerArcRoot_one_im_neg {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (lowerArcRoot s 1).im < 0 := by
  have hc : lowerArcReferenceRoot 1 = ((-4 / Real.sqrt 3 : ℝ) : ℂ) * I := by
    rw [lowerArcReferenceRoot_endpoints.2]
    push_cast
    ring
  have hr := lowerSqrt_re_pos_of_re_pos
    (lt_trans (by norm_num) (lowerArcRatio_real_lower hs 1))
  norm_num only [Complex.ofReal_one] at hr
  rw [lowerArcRoot, hc]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num))) hr

/-- Actual matching at u=1; no closed-lift or branch-matching premise. -/
theorem lowerContour_join {s : ℂ} (hs : s ∈ lowerContourDomain) :
    lowerLineRoot s 1 = lowerArcRoot s 0 := by
  have ha := lowerArcRoot_square s 0
  have hl := lowerLineRoot_square s 1
  norm_num only [Complex.ofReal_zero, Complex.ofReal_one] at ha hl
  rw [lowerArc_endpoints.1] at ha
  rw [lowerLine_endpoints.2] at hl
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hl.trans ha.symm) with he | he
  · exact he
  · have hr := congrArg Complex.re he
    have h1 := lowerLineRoot_re_neg hs 1
    norm_num only [Complex.ofReal_one] at h1
    have h2 := lowerArcRoot_zero_re_neg hs
    simp only [Complex.neg_re] at hr
    linarith

/-- Actual matching at u=-4, with the negative-imaginary base sheet. -/
theorem lowerContour_closed {s : ℂ} (hs : s ∈ lowerContourDomain) :
    lowerArcRoot s 1 = lowerLineRoot s 0 := by
  have ha := lowerArcRoot_square s 1
  have hl := lowerLineRoot_square s 0
  norm_num only [Complex.ofReal_zero, Complex.ofReal_one] at ha hl
  rw [lowerArc_endpoints.2] at ha
  rw [lowerLine_endpoints.1] at hl
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (ha.trans hl.symm) with he | he
  · exact he
  · have hr := congrArg Complex.im he
    have h1 := lowerLineRoot_im_neg hs 0
    norm_num only [Complex.ofReal_zero] at h1
    have h2 := lowerArcRoot_one_im_neg hs
    simp only [Complex.neg_im] at hr
    linarith

lemma lowerContour_regular_point (u r s : ℂ) (he : r ^ 2 = nativeCubic u s) (hr : r ≠ 0) :
    (nativeWeierstrass s).toAffine.Nonsingular u (((Real.sqrt 3 : ℝ) : ℂ) * r) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(nativeWeierstrass_equation_iff _ _ _).mpr he, Or.inr ?_⟩
  simpa only [nativeWeierstrass, zero_mul, add_zero, mul_assoc] using
    mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero native_vertical_scale_ne_zero hr)

end WP.Analysis.PainleveNativeLowerContour
