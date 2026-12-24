import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalPeriodBasis

/-! The actual root segment and its original continuously calibrated sheet.
No identification with the original J is an input to this source. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveOriginalSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open scoped Topology

def segmentScale (s : ℂ) : ℂ := nativeRoot3 s - nativeRoot1 s
def segmentModulus (s : ℂ) : ℂ :=
  (nativeRoot1 s - nativeRoot3 s) / (nativeRoot2 s - nativeRoot3 s)
def segmentZeta (s : ℂ) : ℂ := (segmentModulus s)⁻¹
def segmentWeight (t : ℝ) : ℝ := Real.sqrt (t * (1 - t))
def rootSegmentPoint (s : ℂ) (t : ℝ) : ℂ := nativeRoot3 s - segmentScale s * (t : ℂ)
def rootSegmentIntegral (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, (segmentWeight t : ℂ) * sqrt (segmentZeta s - (t : ℂ))
def rootSegmentPeriod (s : ℂ) : ℂ :=
  (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) * segmentScale s ^ 2 * sqrt (segmentScale s) *
    rootSegmentIntegral s

def rootSegmentRoot (s : ℂ) (t : ℝ) : ℂ :=
  (-I / ((Real.sqrt 3 : ℝ) : ℂ)) * segmentScale s * sqrt (segmentScale s) *
    (segmentWeight t : ℂ) * sqrt (segmentZeta s - (t : ℂ))

lemma actual_roots_sum {s : ℂ} (hs : 0 < s.im) :
    nativeRoot1 s + nativeRoot2 s + nativeRoot3 s = -3 := by
  have h0 := nativeCubic_factor s 0 hs
  have h1 := nativeCubic_factor s 1 hs
  have hm := nativeCubic_factor s (-1) hs
  unfold nativeCubic at h0 h1 hm
  linear_combination (3 / 2 : ℂ) * (h1 + hm - 2 * h0)

lemma segmentScale_re {s : ℂ} (hs : 0 < s.im) : 2 < (segmentScale s).re := by
  have hl := nativeRoots_locations hs
  simp only [segmentScale, sub_re]
  linarith [hl.2.1, hl.2.2.2.2]
lemma segmentScale_ne_zero {s : ℂ} (hs : 0 < s.im) : segmentScale s ≠ 0 := by
  intro he
  have hr := segmentScale_re hs
  rw [he, zero_re] at hr
  linarith
lemma upper_lower_roots_ne {s : ℂ} (hs : 0 < s.im) : nativeRoot2 s - nativeRoot3 s ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  have hl := nativeRoots_locations hs
  simp only [sub_im, zero_im] at hi
  linarith [hl.2.2.1, hl.2.2.2.1]

/-- The orientation follows from the actual labelled roots and Vieta, on all H. -/
lemma segmentModulus_im_pos {s : ℂ} (hs : 0 < s.im) : 0 < (segmentModulus s).im := by
  have hl := nativeRoots_locations hs
  have hr := congrArg Complex.re (actual_roots_sum hs)
  have hi := congrArg Complex.im (actual_roots_sum hs)
  norm_num only [add_re, add_im] at hr hi
  have heR : (nativeRoot2 s).re = -3 - (nativeRoot1 s).re - (nativeRoot3 s).re := by
    norm_num at hr
    linarith
  have heI : (nativeRoot2 s).im = -(nativeRoot1 s).im - (nativeRoot3 s).im := by
    norm_num at hi
    linarith
  rw [segmentModulus, Complex.div_im, ← sub_div]
  apply div_pos ?_ (Complex.normSq_pos.mpr (upper_lower_roots_ne hs))
  simp only [sub_re, sub_im]
  rw [heR, heI]
  have h1 : 0 < ((nativeRoot1 s).re + 1) * (nativeRoot3 s).im :=
    mul_pos_of_neg_of_neg (by linarith [hl.2.1]) hl.2.2.2.1
  have h2 : ((nativeRoot3 s).re + 1) * (nativeRoot1 s).im < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hl.2.2.2.2]) hl.1
  nlinarith

lemma segmentModulus_ne_zero {s : ℂ} (hs : 0 < s.im) : segmentModulus s ≠ 0 := by
  intro he
  have hh := segmentModulus_im_pos hs
  rw [he, zero_im] at hh
  linarith
lemma segmentZeta_im_neg {s : ℂ} (hs : 0 < s.im) : (segmentZeta s).im < 0 := by
  rw [segmentZeta, Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (segmentModulus_im_pos hs))
    (Complex.normSq_pos.mpr (segmentModulus_ne_zero hs))
lemma segmentZeta_formula {s : ℂ} (hs : 0 < s.im) :
    segmentZeta s = (nativeRoot3 s - nativeRoot2 s) / segmentScale s := by
  unfold segmentZeta segmentModulus
  rw [inv_div]
  have hd : nativeRoot1 s - nativeRoot3 s ≠ 0 := by
    intro he
    exact segmentScale_ne_zero hs (by dsimp [segmentScale]; linear_combination -he)
  apply (div_eq_div_iff hd (segmentScale_ne_zero hs)).mpr
  unfold segmentScale
  ring

lemma segmentRadicand_slit {s : ℂ} (hs : 0 < s.im) (t : ℝ) :
    segmentZeta s - (t : ℂ) ∈ slitPlane := by
  apply Or.inr
  simpa using (segmentZeta_im_neg hs).ne
lemma segmentScale_slit {s : ℂ} (hs : 0 < s.im) : segmentScale s ∈ slitPlane :=
  Or.inl (lt_trans (by norm_num) (segmentScale_re hs))

lemma segmentWeight_continuous : Continuous segmentWeight := by
  unfold segmentWeight
  fun_prop
lemma segmentWeight_nonneg (t : ℝ) : 0 ≤ segmentWeight t := Real.sqrt_nonneg _
lemma segmentWeight_square {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segmentWeight t ^ 2 = t * (1 - t) :=
  Real.sq_sqrt (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

lemma rootSegmentPoint_im_neg {s : ℂ} (hs : 0 < s.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (rootSegmentPoint s t).im < 0 := by
  have hl := nativeRoots_locations hs
  have he : rootSegmentPoint s t = (1 - t : ℝ) * nativeRoot3 s + (t : ℂ) * nativeRoot1 s := by
    dsimp [rootSegmentPoint, segmentScale]
    push_cast
    ring
  rw [he]
  simp only [add_im, mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hl.2.2.2.1.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos ht.1 hl.1.le
  by_cases ht0 : t = 0
  · simp only [ht0] at *
    linarith [hl.2.2.2.1]
  · have hh := mul_neg_of_pos_of_neg (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hl.1
    nlinarith

lemma rootSegment_root_factor {s : ℂ} (hs : 0 < s.im) (t : ℝ) :
    nativeCubic (rootSegmentPoint s t) s =
      -(segmentScale s ^ 3) / 3 * (t : ℂ) * (1 - (t : ℂ)) * (segmentZeta s - (t : ℂ)) := by
  rw [nativeCubic_factor s _ hs, segmentZeta_formula hs]
  have ha : nativeRoot3 s - nativeRoot1 s ≠ 0 := segmentScale_ne_zero hs
  dsimp only [rootSegmentPoint, segmentScale]
  field_simp [ha]
  ring

lemma rootSegmentRoot_square {s : ℂ} (hs : 0 < s.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rootSegmentRoot s t ^ 2 = nativeCubic (rootSegmentPoint s t) s := by
  have hw : ((segmentWeight t : ℂ)) ^ 2 = (t : ℂ) * (1 - (t : ℂ)) := by
    exact_mod_cast segmentWeight_square ht
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [rootSegment_root_factor hs, rootSegmentRoot, mul_pow, mul_pow, mul_pow, mul_pow,
    div_pow, hscale, lowerSqrt_square, lowerSqrt_square, hw]
  norm_num
  ring

lemma rootSegmentIntegral_integrable {s : ℂ} (hs : 0 < s.im) :
    IntervalIntegrable (fun t : ℝ => (segmentWeight t : ℂ) * sqrt (segmentZeta s - (t : ℂ)))
      volume 0 1 := by
  have hc : Continuous (fun t : ℝ => sqrt (segmentZeta s - (t : ℂ))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.differentiableAt_sqrt (segmentRadicand_slit hs t)).continuousAt.comp
        (f := fun t : ℝ => segmentZeta s - (t : ℂ)) (by fun_prop)
  exact ((Complex.continuous_ofReal.comp segmentWeight_continuous).mul hc).intervalIntegrable _ _

/-- The lower root segment is removed; the half-plane condition is on the
ordinary coordinate, not an assumed root-free homotopy. -/
def rootSegmentSet (s : ℂ) : Set ℂ := rootSegmentPoint s '' Icc (0 : ℝ) 1
def rootCutDomain (s : ℂ) : Set ℂ := {u | u.im ≤ 0 ∧ u ∉ rootSegmentSet s}
def rootCutRatio (s u : ℂ) : ℂ := (u - nativeRoot1 s) / (u - nativeRoot3 s)
def rootCutRoot (s u : ℂ) : ℂ :=
  -(u - nativeRoot3 s) * sqrt (rootCutRatio s u) * sqrt (u - nativeRoot2 s) /
    ((Real.sqrt 3 : ℝ) : ℂ)

lemma root3_mem_segment (s : ℂ) : nativeRoot3 s ∈ rootSegmentSet s := by
  refine ⟨0, by norm_num, ?_⟩
  simp [rootSegmentPoint]
lemma root1_mem_segment (s : ℂ) : nativeRoot1 s ∈ rootSegmentSet s := by
  refine ⟨1, by norm_num, ?_⟩
  simp [rootSegmentPoint, segmentScale]
lemma rootCut_ne_r3 {s u : ℂ} (hu : u ∉ rootSegmentSet s) : u - nativeRoot3 s ≠ 0 := by
  intro he
  exact hu ((sub_eq_zero.mp he) ▸ root3_mem_segment s)

lemma rootCutRatio_slit {s u : ℂ} (hu : u ∉ rootSegmentSet s) :
    rootCutRatio s u ∈ slitPlane := by
  have hden := rootCut_ne_r3 hu
  by_contra hn
  have hr : (rootCutRatio s u).re ≤ 0 := by
    exact le_of_not_gt (fun h => hn (Or.inl h))
  have hi : (rootCutRatio s u).im = 0 := by
    exact not_ne_iff.mp (fun h => hn (Or.inr h))
  have hez : rootCutRatio s u = ((rootCutRatio s u).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  let t : ℝ := 1 / (1 - (rootCutRatio s u).re)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact (div_pos (by norm_num) (by linarith : 0 < 1 - (rootCutRatio s u).re)).le
    · exact (div_le_one (by linarith : 0 < 1 - (rootCutRatio s u).re)).mpr (by linarith)
  apply hu
  refine ⟨t, ht, ?_⟩
  have hc : (1 - rootCutRatio s u) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [sub_re, one_re, zero_re] at hh
    linarith
  have he : (1 - rootCutRatio s u) * (u - nativeRoot3 s) =
      nativeRoot1 s - nativeRoot3 s := by
    unfold rootCutRatio
    field_simp [hden]
    ring
  dsimp only [rootSegmentPoint, t]
  have htcast : ((1 / (1 - (rootCutRatio s u).re) : ℝ) : ℂ) =
      1 / (1 - rootCutRatio s u) := by rw [hez]; push_cast; rfl
  rw [htcast]
  apply (mul_left_cancel₀ hc)
  unfold segmentScale
  field_simp [hc]
  linear_combination -he

lemma rootCut_factors_slit {s u : ℂ} (hs : 0 < s.im) (hu : u ∈ rootCutDomain s) :
    rootCutRatio s u ∈ slitPlane ∧ u - nativeRoot2 s ∈ slitPlane := by
  refine ⟨rootCutRatio_slit hu.2, Or.inr ?_⟩
  have hl := nativeRoots_locations hs
  simp only [sub_im]
  exact (show u.im - (nativeRoot2 s).im < 0 by linarith [hu.1, hl.2.2.1]).ne

lemma rootCutRoot_square {s u : ℂ} (hs : 0 < s.im) (hu : u - nativeRoot3 s ≠ 0) :
    rootCutRoot s u ^ 2 = nativeCubic u s := by
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [rootCutRoot, div_pow, mul_pow, mul_pow, neg_sq, lowerSqrt_square,
    lowerSqrt_square, hscale, rootCutRatio, nativeCubic_factor s u hs]
  field_simp [hu]

lemma rootCutRoot_analytic {s u : ℂ} (hs : 0 < s.im) (hu : u ∈ rootCutDomain s) :
    AnalyticAt ℂ (rootCutRoot s) u := by
  have hcut := rootCut_factors_slit hs hu
  have hQ : AnalyticAt ℂ (rootCutRatio s) u :=
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (rootCut_ne_r3 hu.2)
  have hR : AnalyticAt ℂ (fun v => sqrt (rootCutRatio s v)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hcut.1).comp hQ
  have hT : AnalyticAt ℂ (fun v => sqrt (v - nativeRoot2 s)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hcut.2).comp
      (f := fun v => v - nativeRoot2 s) (analyticAt_id.sub analyticAt_const)
  exact ((((analyticAt_id.sub analyticAt_const).neg).mul hR).mul hT).div_const

lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : sqrt z ≠ 0 := by
  intro he
  have hh := lowerSqrt_square z
  rw [he, zero_pow (by norm_num)] at hh
  exact hz hh.symm

lemma rootCutRoot_ne_zero {s u : ℂ} (hs : 0 < s.im) (hu : u ∈ rootCutDomain s) :
    rootCutRoot s u ≠ 0 := by
  have hcut := rootCut_factors_slit hs hu
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (rootCut_ne_r3 hu.2))
    (complex_sqrt_ne_zero (Complex.slitPlane_ne_zero hcut.1)))
    (complex_sqrt_ne_zero (Complex.slitPlane_ne_zero hcut.2))) native_vertical_scale_ne_zero

lemma segment_last_sqrt_product {s : ℂ} (hs : 0 < s.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sqrt (rootSegmentPoint s t - nativeRoot2 s) =
      sqrt (segmentScale s) * sqrt (segmentZeta s - (t : ℂ)) := by
  let A := sqrt (segmentScale s)
  let B := sqrt (segmentZeta s - (t : ℂ))
  have hAr : 0 < A.re := lowerSqrt_re_pos_of_re_pos (lt_trans (by norm_num) (segmentScale_re hs))
  have hBr : 0 < B.re := sqrt_re_pos_of_im_ne (by simpa using (segmentZeta_im_neg hs).ne)
  have hBi : B.im < 0 := sqrt_im_neg_of_im_neg (by simpa using segmentZeta_im_neg hs)
  have hsquare : (A * B) ^ 2 = rootSegmentPoint s t - nativeRoot2 s := by
    rw [mul_pow, show A ^ 2 = segmentScale s from lowerSqrt_square _,
      show B ^ 2 = segmentZeta s - (t : ℂ) from lowerSqrt_square _, segmentZeta_formula hs]
    dsimp only [rootSegmentPoint]
    field_simp [segmentScale_ne_zero hs]
    ring
  have hi : (rootSegmentPoint s t - nativeRoot2 s).im < 0 := by
    have hl := nativeRoots_locations hs
    simp only [sub_im]
    linarith [rootSegmentPoint_im_neg hs ht, hl.2.2.1]
  have hCr : 0 < (A * B).re := by
    by_cases hAi : 0 ≤ A.im
    · simp only [mul_re]
      nlinarith [mul_pos hAr hBr, mul_nonpos_of_nonneg_of_nonpos hAi hBi.le]
    · have hCi : (A * B).im < 0 := by
        simp only [mul_im]
        nlinarith [mul_neg_of_pos_of_neg hAr hBi,
          mul_neg_of_neg_of_pos (lt_of_not_ge hAi) hBr]
      have hh := congrArg Complex.im hsquare
      rw [pow_two] at hh
      change (A * B).re * (A * B).im + (A * B).im * (A * B).re =
        (rootSegmentPoint s t - nativeRoot2 s).im at hh
      by_contra! hn
      have hp := mul_nonneg_of_nonpos_of_nonpos hn hCi.le
      nlinarith
  apply eq_of_square_of_re_pos ((lowerSqrt_square _).trans hsquare.symm)
    (sqrt_re_pos_of_im_ne hi.ne) hCr

end WP.Analysis.PainleveOriginalSchwarz
