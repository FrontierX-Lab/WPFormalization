import Papers.WP.Proof.Analysis.Painleve.CCH.ActualLocalSchwarzMap

/-! The original three roots, their static reflection and complementary sheets.
These are period statements only: the nonautonomous PI return is not reflected. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveSchwarzMiddle
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open scoped Topology

/-- The static upper-half-plane reflection fixes the actual cubic normalization. -/
def periodReflection (s : ℂ) : ℂ := -4 / 3 - star s

def reflectionLens : Set ℂ :=
  note9FullDomain ∩ {s | periodReflection s ∈ note9FullDomain}

lemma periodReflection_im (s : ℂ) : (periodReflection s).im = s.im := by
  simp [periodReflection]
lemma periodReflection_involution (s : ℂ) : periodReflection (periodReflection s) = s := by
  simp [periodReflection]
lemma nativeCubic_reflection (s u : ℂ) :
    nativeCubic (-2 - star u) (periodReflection s) = -star (nativeCubic u s) := by
  simp [nativeCubic, periodReflection]
  ring

lemma actual_roots_pairwise_sum {s : ℂ} (hs : 0 < s.im) :
    nativeRoot1 s * nativeRoot2 s + nativeRoot2 s * nativeRoot3 s +
      nativeRoot3 s * nativeRoot1 s = 0 := by
  have hp := nativeCubic_factor s 1 hs
  have hm := nativeCubic_factor s (-1) hs
  unfold nativeCubic at hp hm
  linear_combination -(3 / 2 : ℂ) * (hp - hm)

lemma actual_roots_real_barycenter {s : ℂ} (hs : 0 < s.im) :
    ((nativeRoot1 s).re - (nativeRoot2 s).re) * (nativeRoot1 s).im +
      ((nativeRoot3 s).re - (nativeRoot2 s).re) * (nativeRoot3 s).im = 0 := by
  have hh := congrArg Complex.im (actual_roots_pairwise_sum hs)
  have hi := congrArg Complex.im (actual_roots_sum hs)
  simp only [add_im, mul_im, zero_im] at hh
  norm_num only [add_im] at hi
  have he : (nativeRoot2 s).im = -(nativeRoot1 s).im - (nativeRoot3 s).im := by
    norm_num at hi
    linarith
  rw [he] at hh
  linear_combination -hh

lemma actual_roots_re_order {s : ℂ} (hs : 0 < s.im) :
    (nativeRoot1 s).re < (nativeRoot2 s).re ∧
      (nativeRoot2 s).re < (nativeRoot3 s).re := by
  have hl := nativeRoots_locations hs
  have hb := actual_roots_real_barycenter hs
  constructor
  · by_contra! hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hl.1.le
    have h3 := mul_neg_of_pos_of_neg
      (show 0 < (nativeRoot3 s).re - (nativeRoot2 s).re by
        linarith [hl.2.1, hl.2.2.2.2]) hl.2.2.2.1
    linarith
  · by_contra! hn
    have h1 := mul_pos_of_neg_of_neg
      (show (nativeRoot1 s).re - (nativeRoot2 s).re < 0 by
        linarith [hl.2.1, hl.2.2.2.2]) hl.1
    have h3 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) hl.2.2.2.1.le
    linarith

lemma actual_root1_ne_zero {s : ℂ} (hs : 0 < s.im) : nativeRoot1 s ≠ 0 := by
  intro he
  have hh := (nativeRoots_locations hs).1
  rw [he, zero_im] at hh
  linarith
lemma actual_root2_ne_zero {s : ℂ} (hs : 0 < s.im) : nativeRoot2 s ≠ 0 := by
  intro he
  have hh := (nativeRoots_locations hs).2.2.1
  rw [he, zero_im] at hh
  linarith
lemma actual_root3_ne_zero {s : ℂ} (hs : 0 < s.im) : nativeRoot3 s ≠ 0 := by
  intro he
  have hh := (nativeRoots_locations hs).2.2.2.1
  rw [he, zero_im] at hh
  linarith

lemma actual_roots_reciprocal_sum {s : ℂ} (hs : 0 < s.im) :
    (nativeRoot1 s)⁻¹ + (nativeRoot2 s)⁻¹ + (nativeRoot3 s)⁻¹ = 0 := by
  have h1 := actual_root1_ne_zero hs
  have h2 := actual_root2_ne_zero hs
  have h3 := actual_root3_ne_zero hs
  have hp := actual_roots_pairwise_sum hs
  field_simp [h1, h2, h3]
  linear_combination hp

/-- Positive reciprocal-square weights supply the actual zero critical point;
this is the elementary finite cubic instance of Gauss--Lucas. -/
lemma actual_roots_weighted_zero {s : ℂ} (hs : 0 < s.im) :
    nativeRoot1 s / (normSq (nativeRoot1 s) : ℂ) +
      nativeRoot2 s / (normSq (nativeRoot2 s) : ℂ) +
      nativeRoot3 s / (normSq (nativeRoot3 s) : ℂ) = 0 := by
  have hh := actual_roots_reciprocal_sum hs
  have hr := congrArg Complex.re hh
  have hi := congrArg Complex.im hh
  simp only [add_re, inv_re, zero_re] at hr
  simp only [add_im, inv_im, zero_im] at hi
  apply Complex.ext
  · simpa only [add_re, div_ofReal_re, zero_re] using hr
  · simp only [add_im, div_ofReal_im, zero_im]
    linear_combination -hi

lemma reflected_root1 {s : ℂ} (hs : 0 < s.im) :
    nativeRoot1 (periodReflection s) = -2 - star (nativeRoot3 s) := by
  have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  symm
  apply (nativeRoot1_unique hΦ _).mp
  refine ⟨?_, ?_, ?_⟩
  · rw [nativeCubic_reflection, show nativeCubic (nativeRoot3 s) s = 0 from
      cardanoRoot_equation 0 hs]
    simp
  · simpa using (nativeRoots_locations hs).2.2.2.1
  · change -2 - (nativeRoot3 s).re < (-2 : ℝ)
    linarith [(nativeRoots_locations hs).2.2.2.2]

lemma reflected_root2 {s : ℂ} (hs : 0 < s.im) :
    nativeRoot2 (periodReflection s) = -2 - star (nativeRoot2 s) := by
  have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  symm
  apply (nativeRoot2_unique hΦ _).mp
  refine ⟨?_, ?_⟩
  · rw [nativeCubic_reflection, show nativeCubic (nativeRoot2 s) s = 0 from
      cardanoRoot_equation 1 hs]
    simp
  · simpa using (nativeRoots_locations hs).2.2.1

lemma reflected_root3 {s : ℂ} (hs : 0 < s.im) :
    nativeRoot3 (periodReflection s) = -2 - star (nativeRoot1 s) := by
  have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  symm
  apply (nativeRoot3_unique hΦ _).mp
  refine ⟨?_, ?_, ?_⟩
  · rw [nativeCubic_reflection, show nativeCubic (nativeRoot1 s) s = 0 from
      cardanoRoot_equation 2 hs]
    simp
  · simpa using (nativeRoots_locations hs).1
  · change 0 < -2 - (nativeRoot1 s).re
    linarith [(nativeRoots_locations hs).2.1]


/-- The actual noncollinear root triangle has this strictly negative area. -/
lemma actual_root_triangle_area_neg {s : ℂ} (hs : 0 < s.im) :
    ((nativeRoot3 s).re - (nativeRoot2 s).re) *
        ((nativeRoot1 s).im - (nativeRoot2 s).im) -
      ((nativeRoot3 s).im - (nativeRoot2 s).im) *
        ((nativeRoot1 s).re - (nativeRoot2 s).re) < 0 := by
  have hm := segmentModulus_im_pos hs
  rw [segmentModulus, Complex.div_im, ← sub_div] at hm
  have hd := normSq_pos.mpr (upper_lower_roots_ne hs)
  have hp := (div_pos_iff_of_pos_right hd).mp hm
  simp only [sub_re, sub_im] at hp
  nlinarith

/-- The r2-r3 edge crosses the positive real axis. The sign follows from the
actual critical-point barycenter and calibrated root orientation. -/
lemma actual_root23_axis_cross_pos {s : ℂ} (hs : 0 < s.im) :
    (nativeRoot3 s).re * (nativeRoot2 s).im -
      (nativeRoot2 s).re * (nativeRoot3 s).im > 0 := by
  let w1 : ℝ := (normSq (nativeRoot1 s))⁻¹
  let w2 : ℝ := (normSq (nativeRoot2 s))⁻¹
  let w3 : ℝ := (normSq (nativeRoot3 s))⁻¹
  have h1 : 0 < w1 := inv_pos.mpr (normSq_pos.mpr (actual_root1_ne_zero hs))
  have h2 : 0 < w2 := inv_pos.mpr (normSq_pos.mpr (actual_root2_ne_zero hs))
  have h3 : 0 < w3 := inv_pos.mpr (normSq_pos.mpr (actual_root3_ne_zero hs))
  have hR : (nativeRoot1 s).re * w1 + (nativeRoot2 s).re * w2 +
      (nativeRoot3 s).re * w3 = 0 := by
    have hh := congrArg Complex.re (actual_roots_weighted_zero hs)
    simp only [add_re, div_ofReal_re, zero_re] at hh
    simpa only [div_eq_mul_inv, w1, w2, w3] using hh
  have hI : (nativeRoot1 s).im * w1 + (nativeRoot2 s).im * w2 +
      (nativeRoot3 s).im * w3 = 0 := by
    have hh := congrArg Complex.im (actual_roots_weighted_zero hs)
    simp only [add_im, div_ofReal_im, zero_im] at hh
    simpa only [div_eq_mul_inv, w1, w2, w3] using hh
  let area : ℝ := ((nativeRoot3 s).re - (nativeRoot2 s).re) *
      ((nativeRoot1 s).im - (nativeRoot2 s).im) -
    ((nativeRoot3 s).im - (nativeRoot2 s).im) *
      ((nativeRoot1 s).re - (nativeRoot2 s).re)
  let C : ℝ := (nativeRoot2 s).re * (nativeRoot3 s).im -
    (nativeRoot3 s).re * (nativeRoot2 s).im
  have he : (w1 + w2 + w3) * C = w1 * area := by
    dsimp [area, C]
    linear_combination ((nativeRoot3 s).im - (nativeRoot2 s).im) * hR -
      ((nativeRoot3 s).re - (nativeRoot2 s).re) * hI
  have hm := mul_neg_of_pos_of_neg h1 (actual_root_triangle_area_neg hs)
  change w1 * area < 0 at hm
  have hw : 0 < w1 + w2 + w3 := by linarith
  have hC : C < 0 := by nlinarith
  dsimp [C] at hC
  linarith

def hatSegmentScale (s : ℂ) : ℂ := nativeRoot3 s - nativeRoot2 s
def hatSegmentPoint (s : ℂ) (t : ℝ) : ℂ := nativeRoot2 s + hatSegmentScale s * (t : ℂ)
def hatSegmentSet (s : ℂ) : Set ℂ := hatSegmentPoint s '' Icc (0 : ℝ) 1

lemma hatSegmentScale_re_pos {s : ℂ} (hs : 0 < s.im) : 0 < (hatSegmentScale s).re := by
  simp only [hatSegmentScale, sub_re]
  exact sub_pos.mpr (actual_roots_re_order hs).2
lemma hatSegmentScale_im_neg {s : ℂ} (hs : 0 < s.im) : (hatSegmentScale s).im < 0 := by
  have hl := nativeRoots_locations hs
  simp only [hatSegmentScale, sub_im]
  linarith [hl.2.2.1, hl.2.2.2.1]
lemma hatSegmentScale_ne_zero {s : ℂ} (hs : 0 < s.im) : hatSegmentScale s ≠ 0 := by
  intro he
  have hh := hatSegmentScale_re_pos hs
  rw [he, zero_re] at hh
  linarith

lemma hatSegmentPoint_re (s : ℂ) (t : ℝ) :
    (hatSegmentPoint s t).re = (1 - t) * (nativeRoot2 s).re + t * (nativeRoot3 s).re := by
  simp only [hatSegmentPoint, hatSegmentScale, add_re, sub_re, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero]
  ring
lemma hatSegmentPoint_im (s : ℂ) (t : ℝ) :
    (hatSegmentPoint s t).im = (1 - t) * (nativeRoot2 s).im + t * (nativeRoot3 s).im := by
  simp only [hatSegmentPoint, hatSegmentScale, add_im, sub_im, mul_im, ofReal_re, ofReal_im,
    mul_zero, zero_add]
  ring

lemma hatSegmentPoint_axis_side {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (hx : (hatSegmentPoint s t).re ≤ 0) : 0 < (hatSegmentPoint s t).im := by
  have he : ((nativeRoot3 s).re - (nativeRoot2 s).re) * (hatSegmentPoint s t).im =
      ((nativeRoot3 s).im - (nativeRoot2 s).im) * (hatSegmentPoint s t).re +
        ((nativeRoot3 s).re * (nativeRoot2 s).im -
          (nativeRoot2 s).re * (nativeRoot3 s).im) := by
    rw [hatSegmentPoint_re, hatSegmentPoint_im]
    ring
  have hr := (actual_roots_re_order hs).2
  have hl := nativeRoots_locations hs
  have hm := mul_nonneg_of_nonpos_of_nonpos
    (show (nativeRoot3 s).im - (nativeRoot2 s).im ≤ 0 by linarith [hl.2.2.1, hl.2.2.2.1]) hx
  have hc := actual_root23_axis_cross_pos hs
  nlinarith

lemma hatSegmentPoint_right_of_r1 {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (nativeRoot1 s).re < (hatSegmentPoint s t).re := by
  have hr := actual_roots_re_order hs
  rw [hatSegmentPoint_re]
  have h1 := mul_nonneg ht.1 (sub_pos.mpr hr.2).le
  nlinarith [hr.1]

lemma convex_pair_norm_lt_four {a b : ℂ} (ha : ‖a‖ < 4) (hb : ‖b‖ < 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖(1 - t : ℝ) • a + t • b‖ < 4 := by
  have hh := norm_add_le ((1 - t : ℝ) • a) (t • b)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at hh
  by_cases he : t = 1
  · subst t
    simpa using hb
  · have h1 := mul_lt_mul_of_pos_left ha (show 0 < 1 - t by grind)
    have h2 := mul_le_mul_of_nonneg_left hb.le ht.1
    linarith

lemma hatSegmentPoint_norm {s : ℂ} (hs : s ∈ note9FullDomain) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖hatSegmentPoint s t‖ < 4 := by
  have he : hatSegmentPoint s t = (1 - t : ℝ) • nativeRoot2 s + t • nativeRoot3 s := by
    dsimp [hatSegmentPoint, hatSegmentScale]
    push_cast
    ring
  rw [he]
  exact convex_pair_norm_lt_four (original_roots_norm hs).2.1 (original_roots_norm hs).2.2 ht

lemma hatSegmentPoint_mem_hatInterior {s : ℂ} (hs : s ∈ note9FullDomain) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : hatSegmentPoint s t ∈ hatInterior := by
  have hn := hatSegmentPoint_norm hs ht
  have hr := abs_le.mp (abs_re_le_norm (hatSegmentPoint s t))
  have hi := abs_le.mp (abs_im_le_norm (hatSegmentPoint s t))
  refine ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.2], ?_⟩
  by_cases hx : -1 < (hatSegmentPoint s t).re
  · exact Or.inl ⟨hx, by linarith [hi.1]⟩
  · exact Or.inr (hatSegmentPoint_axis_side hs.1 (by linarith))


def hatCutRatio (s u : ℂ) : ℂ := (u - nativeRoot3 s) / (u - nativeRoot2 s)
def hatCutRoot (s u : ℂ) : ℂ :=
  (u - nativeRoot2 s) * sqrt (hatCutRatio s u) * sqrt (u - nativeRoot1 s) /
    ((Real.sqrt 3 : ℝ) : ℂ)
def hatCutDomain (s : ℂ) : Set ℂ :=
  {u | u ∉ hatSegmentSet s ∧ u - nativeRoot1 s ∈ slitPlane}

def hatSegmentRoot (s : ℂ) (t : ℝ) : ℂ :=
  I / ((Real.sqrt 3 : ℝ) : ℂ) * hatSegmentScale s * (segmentWeight t : ℂ) *
    sqrt (hatSegmentPoint s t - nativeRoot1 s)
def hatSegmentPeriod (s : ℂ) : ℂ :=
  -2 * hatSegmentScale s * (∫ t : ℝ in (0 : ℝ)..1, hatSegmentRoot s t)

lemma hatSegment_endpoints (s : ℂ) :
    hatSegmentPoint s 0 = nativeRoot2 s ∧ hatSegmentPoint s 1 = nativeRoot3 s := by
  simp [hatSegmentPoint, hatSegmentScale]
lemma hatCut_ne_r2 {s u : ℂ} (hu : u ∉ hatSegmentSet s) : u - nativeRoot2 s ≠ 0 := by
  intro he
  exact hu ⟨0, by norm_num, (hatSegment_endpoints s).1.trans (sub_eq_zero.mp he).symm⟩

lemma hatCutRatio_slit {s u : ℂ} (hu : u ∉ hatSegmentSet s) :
    hatCutRatio s u ∈ slitPlane := by
  have hden := hatCut_ne_r2 hu
  by_contra hn
  have hr : (hatCutRatio s u).re ≤ 0 := le_of_not_gt (fun h => hn (Or.inl h))
  have hi : (hatCutRatio s u).im = 0 := not_ne_iff.mp (fun h => hn (Or.inr h))
  have hez : hatCutRatio s u = ((hatCutRatio s u).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  let t : ℝ := 1 / (1 - (hatCutRatio s u).re)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact (div_pos (by norm_num) (by linarith : 0 < 1 - (hatCutRatio s u).re)).le
    · exact (div_le_one (by linarith : 0 < 1 - (hatCutRatio s u).re)).mpr (by linarith)
  have hc : 1 - hatCutRatio s u ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [sub_re, one_re, zero_re] at hh
    linarith
  have he : (1 - hatCutRatio s u) * (u - nativeRoot2 s) =
      nativeRoot3 s - nativeRoot2 s := by
    unfold hatCutRatio
    field_simp [hden]
    ring
  apply hu
  refine ⟨t, ht, ?_⟩
  dsimp only [hatSegmentPoint, t]
  have htcast : ((1 / (1 - (hatCutRatio s u).re) : ℝ) : ℂ) =
      1 / (1 - hatCutRatio s u) := by rw [hez]; push_cast; rfl
  rw [htcast]
  apply mul_left_cancel₀ hc
  unfold hatSegmentScale
  field_simp [hc]
  linear_combination -he

lemma hatCutRoot_square {s u : ℂ} (hs : 0 < s.im) (hu : u - nativeRoot2 s ≠ 0) :
    hatCutRoot s u ^ 2 = nativeCubic u s := by
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hatCutRoot, div_pow, mul_pow, mul_pow, lowerSqrt_square, lowerSqrt_square,
    hscale, hatCutRatio, nativeCubic_factor s u hs]
  field_simp [hu]

lemma hatCutRoot_analytic {s u : ℂ} (hu : u ∈ hatCutDomain s) :
    AnalyticAt ℂ (hatCutRoot s) u := by
  have hQ : AnalyticAt ℂ (hatCutRatio s) u :=
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (hatCut_ne_r2 hu.1)
  have hR : AnalyticAt ℂ (fun v => sqrt (hatCutRatio s v)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (hatCutRatio_slit hu.1)).comp hQ
  have hT : AnalyticAt ℂ (fun v => sqrt (v - nativeRoot1 s)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hu.2).comp
      (f := fun v => v - nativeRoot1 s) (analyticAt_id.sub analyticAt_const)
  exact (((analyticAt_id.sub analyticAt_const).mul hR).mul hT).div_const

lemma hatSegmentRoot_square {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    hatSegmentRoot s t ^ 2 = nativeCubic (hatSegmentPoint s t) s := by
  have hw : ((segmentWeight t : ℂ)) ^ 2 = (t : ℂ) * (1 - (t : ℂ)) := by
    exact_mod_cast segmentWeight_square ht
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hatSegmentRoot, mul_pow, mul_pow, mul_pow, div_pow, I_sq, hscale, hw, lowerSqrt_square,
    nativeCubic_factor s _ hs]
  unfold hatSegmentPoint hatSegmentScale
  ring


lemma hatSegmentRoot_continuousOn {s : ℂ} (hs : 0 < s.im) :
    ContinuousOn (hatSegmentRoot s) (Icc (0 : ℝ) 1) := by
  have hS : ContinuousOn (fun t : ℝ => sqrt (hatSegmentPoint s t - nativeRoot1 s))
      (Icc (0 : ℝ) 1) := fun t ht =>
    ((Complex.differentiableAt_sqrt (Or.inl (by
      simp only [sub_re]
      exact sub_pos.mpr (hatSegmentPoint_right_of_r1 hs ht)))).continuousAt.comp
        (f := fun t => hatSegmentPoint s t - nativeRoot1 s)
        (by unfold hatSegmentPoint; fun_prop)).continuousWithinAt
  have hq : Continuous (fun t : ℝ => (segmentWeight t : ℂ)) :=
    Complex.continuous_ofReal.comp segmentWeight_continuous
  exact (((continuousOn_const.mul continuousOn_const).mul hq.continuousOn).mul hS)


lemma hatCoordinate_not_interior (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatCoordinate i t ∉ hatInterior := by
  intro hu
  rcases hu with ⟨hL, hR, hU, hD⟩
  fin_cases i
  · change (-1 < (hatCoordinate 0 t).re ∧ -6 < (hatCoordinate 0 t).im) ∨
      0 < (hatCoordinate 0 t).im at hD
    have hx : (hatCoordinate 0 t).re = -1 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    have hy : (hatCoordinate 0 t).im ≤ 0 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
      linarith [ht.1]
    rcases hD with ⟨h, _⟩ | h <;> linarith
  · change (-1 < (hatCoordinate 1 t).re ∧ -6 < (hatCoordinate 1 t).im) ∨
      0 < (hatCoordinate 1 t).im at hD
    have hy : (hatCoordinate 1 t).im = -6 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    rcases hD with ⟨_, h⟩ | h <;> linarith
  · change (-1 < (hatCoordinate 2 t).re ∧ -6 < (hatCoordinate 2 t).im) ∨
      0 < (hatCoordinate 2 t).im at hD
    have hy : (hatCoordinate 2 t).im = -6 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    rcases hD with ⟨_, h⟩ | h <;> linarith
  · change (hatCoordinate 3 t).re < 6 at hR
    have hx : (hatCoordinate 3 t).re = 6 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · change (hatCoordinate 4 t).im < 6 at hU
    have hy : (hatCoordinate 4 t).im = 6 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · change (hatCoordinate 5 t).im < 6 at hU
    have hy : (hatCoordinate 5 t).im = 6 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · change -6 < (hatCoordinate 6 t).re at hL
    have hx : (hatCoordinate 6 t).re = -6 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · change (-1 < (hatCoordinate 7 t).re ∧ -6 < (hatCoordinate 7 t).im) ∨
      0 < (hatCoordinate 7 t).im at hD
    have hy : (hatCoordinate 7 t).im = 0 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    have hx : (hatCoordinate 7 t).re ≤ -1 := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
      linarith [ht.2]
    rcases hD with ⟨h, _⟩ | h <;> linarith

lemma hatCoordinate_upper_or_right (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -1 ≤ (hatCoordinate i t).re ∨ 0 ≤ (hatCoordinate i t).im := by
  fin_cases i
  · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
  · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.1]
  · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.1]
  · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
  · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.2]
  · right; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
  · right; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.2]
  · right; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]

lemma hatCutDomain_on_hat {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 8)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : hatCoordinate i t ∈ hatCutDomain s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, he⟩
    have hh := hatSegmentPoint_mem_hatInterior hs hp
    rw [he] at hh
    exact hatCoordinate_not_interior i ht hh
  · have hl := nativeRoots_locations hs.1
    rcases hatCoordinate_upper_or_right i ht with hx | hy
    · apply Or.inl
      simp only [sub_re]
      linarith [hl.2.1]
    · apply Or.inr
      have hh : 0 < (hatCoordinate i t - nativeRoot1 s).im := by
        simp only [sub_im]
        linarith [hl.1]
      exact hh.ne'

lemma sqrt_first_quadrant_strict {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    0 < (sqrt z).im ∧ (sqrt z).im < (sqrt z).re := by
  have hR := lowerSqrt_re_pos_of_re_pos hr
  have hI := lowerSqrt_im_pos_of_im_pos hi
  have hh := congrArg Complex.re (lowerSqrt_square z)
  rw [pow_two] at hh
  change (sqrt z).re * (sqrt z).re - (sqrt z).im * (sqrt z).im = z.re at hh
  exact ⟨hI, by nlinarith⟩

/-- Right-side sign calibration is an actual cubic-root calculation at u=6. -/
lemma hatCutRoot_right_re_pos {s : ℂ} (hs : s ∈ note9FullDomain) :
    0 < (hatCutRoot s 6).re := by
  let A : ℂ := 6 - nativeRoot2 s
  let B : ℂ := 6 - nativeRoot3 s
  let C : ℂ := 6 - nativeRoot1 s
  have hl := nativeRoots_locations hs.1
  have hn := original_roots_norm hs
  have hR (r : ℂ) (hr : ‖r‖ < 4) : 0 < (6 - r).re := by
    have hh := (abs_le.mp (abs_re_le_norm r)).2
    norm_num
    linarith
  have hAr : 0 < A.re := hR _ hn.2.1
  have hBr : 0 < B.re := hR _ hn.2.2
  have hCr : 0 < C.re := hR _ hn.1
  have hAi : A.im < 0 := by
    dsimp [A]
    linarith [hl.2.2.1]
  have hBi : 0 < B.im := by
    dsimp [B]
    linarith [hl.2.2.2.1]
  have hCi : 0 < C.im := by
    dsimp [C]
    linarith [hl.1]
  have hA0 : A ≠ 0 := by intro he; rw [he, zero_re] at hAr; linarith
  have hqi : 0 < (B / A).im := by
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by nlinarith [mul_pos hBi hAr, mul_neg_of_pos_of_neg hBr hAi])
      (normSq_pos.mpr hA0)
  have hAB : A * sqrt (B / A) = sqrt A * sqrt B := by
    apply eq_of_square_of_re_pos
    · rw [mul_pow, mul_pow, lowerSqrt_square, lowerSqrt_square, lowerSqrt_square]
      field_simp [hA0]
    · simp only [mul_re]
      have hqr := lowerSqrt_re_pos_of_im_pos hqi
      have hqi' := lowerSqrt_im_pos_of_im_pos hqi
      nlinarith [mul_pos hAr hqr, mul_neg_of_neg_of_pos hAi hqi']
    · simp only [mul_re]
      have hSrA := lowerSqrt_re_pos_of_re_pos hAr
      have hSiA := sqrt_im_neg_of_im_neg hAi
      have hSrB := lowerSqrt_re_pos_of_re_pos hBr
      have hSiB := lowerSqrt_im_pos_of_im_pos hBi
      nlinarith [mul_pos hSrA hSrB, mul_neg_of_neg_of_pos hSiA hSiB]
  have hBq := sqrt_first_quadrant_strict hBr hBi
  have hCq := sqrt_first_quadrant_strict hCr hCi
  have hBCr : 0 < (sqrt B * sqrt C).re := by
    simp only [mul_re]
    nlinarith [mul_pos (sub_pos.mpr hBq.2) (lowerSqrt_re_pos_of_re_pos hCr),
      mul_pos hBq.1 (sub_pos.mpr hCq.2)]
  have hBCi : 0 < (sqrt B * sqrt C).im := by
    simp only [mul_im]
    nlinarith [mul_pos (lowerSqrt_re_pos_of_re_pos hBr) hCq.1,
      mul_pos hBq.1 (lowerSqrt_re_pos_of_re_pos hCr)]
  have hprod : 0 < (sqrt A * sqrt B * sqrt C).re := by
    rw [show sqrt A * sqrt B * sqrt C = (sqrt B * sqrt C) * sqrt A by ring]
    change 0 < (sqrt B * sqrt C).re * (sqrt A).re -
      (sqrt B * sqrt C).im * (sqrt A).im
    nlinarith [mul_pos hBCr (lowerSqrt_re_pos_of_re_pos hAr),
      mul_neg_of_pos_of_neg hBCi (sqrt_im_neg_of_im_neg hAi)]
  have he : hatCutRoot s 6 = (sqrt A * sqrt B * sqrt C) / ((Real.sqrt 3 : ℝ) : ℂ) := by
    unfold hatCutRoot hatCutRatio
    change A * sqrt (B / A) * sqrt C / _ = _
    rw [hAB]
  rw [he, Complex.div_ofReal_re]
  exact div_pos hprod (Real.sqrt_pos.mpr (by norm_num))

lemma hatCutRoot_right_calibration {s : ℂ} (hs : s ∈ note9FullDomain) :
    hatCutRoot s 6 = sqrt (108 + s) := by
  have hA : (6 : ℂ) - nativeRoot2 s ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    norm_num at hh
    linarith [(original_roots_norm hs).2.1]
  apply eq_of_square_of_re_pos
  · rw [hatCutRoot_square hs.1 hA, lowerSqrt_square]
    unfold nativeCubic
    ring
  · exact hatCutRoot_right_re_pos hs
  · apply lowerSqrt_re_pos_of_re_pos
    have hh := (abs_le.mp (abs_re_le_norm s)).1
    norm_num
    linarith [hs.2]


lemma hatCutRoot_ne_zero {s u : ℂ} (hu : u ∈ hatCutDomain s) : hatCutRoot s u ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (hatCut_ne_r2 hu.1)
    (complex_sqrt_ne_zero (Complex.slitPlane_ne_zero (hatCutRatio_slit hu.1))))
      (complex_sqrt_ne_zero (Complex.slitPlane_ne_zero hu.2))) native_vertical_scale_ne_zero

/-- The explicit complementary cut sheet is the original calibrated eight-piece
lift, including its actual joins. No period or endpoint value selects the sign. -/
theorem hatCutRoot_on_piece {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 8) :
    EqOn (fun t => hatCutRoot s (hatCoordinate i t)) (hatRoot i s) (Icc (0 : ℝ) 1) := by
  have step (j : Fin 8) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1)
      (hbase : hatCutRoot s (hatCoordinate j b) = hatRoot j s b) :
      EqOn (fun t => hatCutRoot s (hatCoordinate j t)) (hatRoot j s) (Icc (0 : ℝ) 1) := by
    let F : ℝ → ℂ := fun t => hatCutRoot s (hatCoordinate j t)
    let G : ℝ → ℂ := hatRoot j s
    have hF : ContinuousOn F (Icc (0 : ℝ) 1) := fun t ht =>
      (hatCutRoot_analytic (hatCutDomain_on_hat hs j ht)).continuousAt.comp_continuousWithinAt
        (hatCoordinate_continuous j).continuousWithinAt
    have hG := hatRoot_continuousOn j hs
    have h0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : G t ≠ 0 := hatRoot_ne_zero j hs ht
    have hc := hF.div hG h0
    have hm : MapsTo (fun t => F t / G t) (Icc (0 : ℝ) 1) ({1, -1} : Set ℂ) := by
      intro t ht
      have hsq : F t ^ 2 = G t ^ 2 := by
        change hatCutRoot s (hatCoordinate j t) ^ 2 = hatRoot j s t ^ 2
        rw [hatCutRoot_square hs.1 (hatCut_ne_r2 (hatCutDomain_on_hat hs j ht).1), hatRoot_square]
      have he : (F t / G t) ^ 2 = 1 := by
        rw [div_pow, hsq, div_self (pow_ne_zero 2 (h0 t ht))]
      simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp he
    intro t ht
    have he := isPreconnected_Icc.constant_of_mapsTo
      ((Set.finite_singleton (-1 : ℂ)).insert 1).isDiscrete hc hm ht hb
    change F t / G t = F b / G b at he
    rw [show F b = G b from hbase, div_self (h0 b hb)] at he
    exact (div_eq_one_iff_eq (h0 t ht)).mp he
  have hj (j : Fin 7)
      (hh : EqOn (fun t => hatCutRoot s (hatCoordinate j.castSucc t))
        (hatRoot j.castSucc s) (Icc (0 : ℝ) 1)) :
      hatCutRoot s (hatCoordinate j.succ 0) = hatRoot j.succ s 0 := by
    have he : hatCoordinate j.succ 0 = hatCoordinate j.castSucc 1 := by
      rw [(hatCoordinate_endpoints _).1, (hatCoordinate_endpoints _).2]
      rfl
    have heq : hatCutRoot s (hatCoordinate j.castSucc 1) = hatRoot j.castSucc s 1 :=
      hh (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    rw [he, heq, hatRoot_joins hs]
  have h3 := step 3 (1 / 2) (by norm_num) (by
    have he : hatCoordinate 3 (1 / 2) = (6 : ℂ) := by
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
      ring
    rw [he, hatCutRoot_right_calibration hs, hatRoot_right_calibration])
  have h4 := step 4 0 (by norm_num) (hj 3 h3)
  have h5 := step 5 0 (by norm_num) (hj 4 h4)
  have h6 := step 6 0 (by norm_num) (hj 5 h5)
  have h7 := step 7 0 (by norm_num) (hj 6 h6)
  have hb0 : hatCutRoot s (hatCoordinate 0 0) = hatRoot 0 s 0 := by
    have he : hatCoordinate 0 0 = hatCoordinate 7 1 := by
      rw [(hatCoordinate_endpoints _).1, (hatCoordinate_endpoints _).2]
      norm_num [hatVertex]
    have heq : hatCutRoot s (hatCoordinate 7 1) = hatRoot 7 s 1 :=
      h7 (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    rw [he, heq, hatRoot_closed s]
  have h0 := step 0 0 (by norm_num) hb0
  have h1 := step 1 0 (by norm_num) (hj 0 h0)
  have h2 := step 2 0 (by norm_num) (hj 1 h1)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

lemma sqrt_star_of_re_pos {z : ℂ} (hz : 0 < z.re) : sqrt (star z) = star (sqrt z) := by
  apply eq_of_square_of_re_pos
  · rw [lowerSqrt_square, ← star_pow, lowerSqrt_square]
  · apply lowerSqrt_re_pos_of_re_pos
    simpa using hz
  · simpa using lowerSqrt_re_pos_of_re_pos hz

lemma sqrt_neg_star_of_im_neg {z : ℂ} (hz : z.im < 0) :
    sqrt (-star z) = -I * star (sqrt z) := by
  apply eq_of_square_of_re_pos
  · rw [mul_pow, neg_sq, I_sq, ← star_pow, lowerSqrt_square, lowerSqrt_square]
    ring
  · apply sqrt_re_pos_of_im_ne
    simpa using hz.ne
  · have he : (-I * star (sqrt z)).re = -(sqrt z).im := by
      simp [Complex.mul_re]
    rw [he]
    exact neg_pos.mpr (sqrt_im_neg_of_im_neg hz)

lemma reflected_segmentScale {s : ℂ} (hs : 0 < s.im) :
    segmentScale (periodReflection s) = star (segmentScale s) := by
  rw [segmentScale, reflected_root3 hs, reflected_root1 hs]
  simp [segmentScale]

lemma reflected_segmentZeta {s : ℂ} (hs : 0 < s.im) :
    segmentZeta (periodReflection s) = 1 - star (segmentZeta s) := by
  have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  rw [segmentZeta_formula hΦ, reflected_root3 hs, reflected_root2 hs,
    reflected_segmentScale hs, segmentZeta_formula hs]
  have ha : star (segmentScale s) ≠ 0 := by simpa using segmentScale_ne_zero hs
  simp only [star_div₀, star_sub]
  field_simp [ha]
  simp only [segmentScale, star_sub]
  ring

lemma segmentWeight_reflect (t : ℝ) : segmentWeight (1 - t) = segmentWeight t := by
  unfold segmentWeight
  congr 1
  ring

lemma reflected_segmentIntegral {s : ℂ} (hs : 0 < s.im) :
    rootSegmentIntegral (periodReflection s) = -I * star (rootSegmentIntegral s) := by
  let F : ℝ → ℂ := fun t => (segmentWeight t : ℂ) *
    sqrt (segmentZeta (periodReflection s) - (t : ℂ))
  have he : rootSegmentIntegral (periodReflection s) = ∫ t : ℝ in (0 : ℝ)..1, F (1 - t) := by
    simpa only [sub_self, sub_zero, rootSegmentIntegral] using
      (intervalIntegral.integral_comp_sub_left F (a := (0 : ℝ)) (b := 1) 1).symm
  rw [he]
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, -I * star ((segmentWeight t : ℂ) *
        sqrt (segmentZeta s - (t : ℂ))) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [F]
      rw [segmentWeight_reflect, reflected_segmentZeta hs]
      have hr : 1 - star (segmentZeta s) - ((1 - t : ℝ) : ℂ) =
          -star (segmentZeta s - (t : ℂ)) := by simp
      rw [hr, sqrt_neg_star_of_im_neg (by simpa using segmentZeta_im_neg hs)]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = -I * star (rootSegmentIntegral s) := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun z : ℂ => -I * z)
        (intervalIntegral.intervalIntegral_conj (f := fun t : ℝ => (segmentWeight t : ℂ) *
          sqrt (segmentZeta s - (t : ℂ))))

lemma reflected_rootSegmentPeriod {s : ℂ} (hs : 0 < s.im) :
    rootSegmentPeriod (periodReflection s) = I * star (rootSegmentPeriod s) := by
  unfold rootSegmentPeriod
  rw [reflected_segmentScale hs, sqrt_star_of_re_pos (by linarith [segmentScale_re hs]),
    reflected_segmentIntegral hs]
  simp only [star_mul, star_div₀, star_neg, star_pow, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, star_ofNat]
  field_simp

theorem originalJ_static_reflection {s : ℂ} (hs : s ∈ reflectionLens) :
    positiveNote9Period s = I * star (positiveNote9Period (periodReflection s)) := by
  rw [originalJ_eq_rootSegment hs.1, originalJ_eq_rootSegment hs.2,
    reflected_rootSegmentPeriod hs.1.1]
  simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_conj]
  linear_combination I_sq * rootSegmentPeriod s

end WP.Analysis.PainleveSchwarzMiddle
