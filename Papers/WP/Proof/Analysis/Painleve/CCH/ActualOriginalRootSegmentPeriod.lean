import Papers.WP.Proof.Analysis.Painleve.CCH.OriginalRootSegmentSheet

/-! The actual original contour comparison. Root-free deformations, both cut
banks and caps must be supplied before any J=root-segment conclusion. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveOriginalSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph
open scoped Topology

lemma originalGraph_cubic_im_pos (i : Fin 6) {s : ℂ} (hs : 0 < s.im)
    (l : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < (nativeCubic (note9Point i l p) s).im := by
  have he : nativeCubic (note9Point i l p) s = nativeCubic (note9Point i l p) 0 + s := by
    unfold nativeCubic
    ring
  rw [he, Complex.add_im]
  linarith [note9Point_cubic_im_nonneg i l hp]

lemma originalGraphRoot_ne_zero (i : Fin 6) {s : ℂ} (hs : 0 < s.im) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : note9Root i s l p ≠ 0 := by
  intro he
  have hh := congrArg Complex.im (note9Root_square i s l p)
  rw [he, zero_pow (by norm_num), zero_im] at hh
  linarith [originalGraph_cubic_im_pos i hs l hp]

lemma originalGraphRoot_continuousOn (i : Fin 6) {s : ℂ} (hs : 0 < s.im) :
    ContinuousOn (fun v : ℝ × ℝ => note9Root i s v.1 v.2) (univ ×ˢ Icc 0 1) := by
  have hP : Continuous (fun v : ℝ × ℝ => nativeCubic (note9Point i v.1 v.2) s) := by
    unfold nativeCubic note9Point note9Real note9Height contourWeight
    fun_prop
  exact (Complex.continuousOn_sqrt.comp hP.continuousOn
    (fun v hv => Or.inr (originalGraph_cubic_im_pos i hs v.1 hv.2).ne')).neg

lemma originalGraphRoot_L_hasDerivAt (i : Fin 6) {s : ℂ} (hs : 0 < s.im) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => note9Root i s y p)
      ((note9Point i l p ^ 2 + 2 * note9Point i l p) * note9PointL i l p /
        (2 * note9Root i s l p)) l := by
  have hu := (note9_coordinate_jets i l p).1
  have hd : DifferentiableAt ℝ (fun y => nativeCubic (note9Point i y p) s) l :=
    (((hu.differentiableAt.pow 3).div_const 3).add
      (hu.differentiableAt.pow 2)).add_const s
  have hsq : DifferentiableAt ℝ Complex.sqrt (nativeCubic (note9Point i l p) s) :=
    (Complex.differentiableAt_sqrt
      (Or.inr (originalGraph_cubic_im_pos i hs l hp).ne')).restrictScalars ℝ
  have hr : DifferentiableAt ℝ (fun y => note9Root i s y p) l := by
    convert (hsq.comp l (f := fun y => nativeCubic (note9Point i y p) s) hd).neg
      using 1
    rfl
  exact actualRoot_hasDerivAt_of_square (u := fun y => note9Point i y p)
    (r := fun y => note9Root i s y p) (s := s) (x := l) hu hr
      (originalGraphRoot_ne_zero i hs l hp) (fun y => note9Root_square i s y p)

lemma originalGraphRoot_P_hasDerivAt (i : Fin 6) {s : ℂ} (hs : 0 < s.im) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (note9Root i s l)
      ((note9Point i l p ^ 2 + 2 * note9Point i l p) * note9PointP i l /
        (2 * note9Root i s l p)) p := by
  have hu := (note9_coordinate_jets i l p).2.1
  have hd : DifferentiableAt ℝ (fun y => nativeCubic (note9Point i l y) s) p :=
    (((hu.differentiableAt.pow 3).div_const 3).add
      (hu.differentiableAt.pow 2)).add_const s
  have hsq : DifferentiableAt ℝ Complex.sqrt (nativeCubic (note9Point i l p) s) :=
    (Complex.differentiableAt_sqrt
      (Or.inr (originalGraph_cubic_im_pos i hs l hp).ne')).restrictScalars ℝ
  have hr : DifferentiableAt ℝ (note9Root i s l) p := by
    convert (hsq.comp p (f := fun y => nativeCubic (note9Point i l y) s) hd).neg
      using 1
    rfl
  exact actualRoot_hasDerivAt_of_square (u := note9Point i l) (r := note9Root i s l)
    (s := s) (x := p) hu hr (originalGraphRoot_ne_zero i hs l hp)
    (fun y => note9Root_square i s l y)

lemma originalGraphForm_L_hasDerivAt (reciprocal : Bool) (i : Fin 6) {s : ℂ}
    (hs : 0 < s.im) (l : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => note9Form reciprocal i s y p) (note9FormL reciprocal i s l p) l := by
  have hr := originalGraphRoot_L_hasDerivAt i hs l hp
  have hP := (note9_coordinate_jets i l p).2.2.1
  cases reciprocal
  · exact hr.mul hP
  · exact hP.div hr (originalGraphRoot_ne_zero i hs l hp)

lemma originalGraphFlux_P_hasDerivAt (reciprocal : Bool) (i : Fin 6) {s : ℂ}
    (hs : 0 < s.im) (l : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (note9Flux reciprocal i s l) (note9FormL reciprocal i s l p) p := by
  have hn := originalGraphRoot_ne_zero i hs l hp
  have hc := square_tangent_flux_coefficients (r := note9Root i s l p)
    (rl := note9RootL i s l p) (rp := note9RootP i s l p)
    (ul := note9PointL i l p) (up := note9PointP i l) (v := note9PointLP i l)
    (q := note9Point i l p ^ 2 + 2 * note9Point i l p) hn
    (by dsimp [note9RootL]; field_simp [hn]) (by dsimp [note9RootP]; field_simp [hn])
  have hr := originalGraphRoot_P_hasDerivAt i hs l hp
  have hL := (note9_coordinate_jets i l p).2.2.2
  cases reciprocal
  · convert hr.mul hL using 1
    · rfl
    · exact hc.1
  · convert hL.div hr hn using 1
    · rfl
    · exact hc.2

lemma originalGraphForms_continuousOn (reciprocal : Bool) (i : Fin 6) {s : ℂ}
    (hs : 0 < s.im) :
    ContinuousOn (fun v : ℝ × ℝ => note9Form reciprocal i s v.1 v.2) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun v : ℝ × ℝ => note9FormL reciprocal i s v.1 v.2) (univ ×ˢ Icc 0 1) := by
  have hR := originalGraphRoot_continuousOn i hs
  have hU : Continuous (fun v : ℝ × ℝ => note9Point i v.1 v.2) := by
    unfold note9Point note9Real note9Height contourWeight
    fun_prop
  have hP : Continuous (fun v : ℝ × ℝ => note9PointP i v.1) := by
    unfold note9PointP contourWeight
    fun_prop
  have hL : Continuous (fun v : ℝ × ℝ => note9PointL i v.1 v.2) := by
    unfold note9PointL note9Height expandedWeightVelocity
    fun_prop
  have hM : Continuous (fun v : ℝ × ℝ => note9PointLP i v.1) := by
    unfold note9PointLP expandedWeightVelocity
    fun_prop
  have hD : ContinuousOn (fun v : ℝ × ℝ => note9RootL i s v.1 v.2) (univ ×ˢ Icc 0 1) :=
    (((hU.continuousOn.pow 2).add (hU.continuousOn.const_mul 2)).mul hL.continuousOn).div
      (hR.const_mul 2) (fun v hv => mul_ne_zero (by norm_num)
        (originalGraphRoot_ne_zero i hs v.1 hv.2))
  cases reciprocal
  · exact ⟨hR.mul hP.continuousOn, (hD.mul hP.continuousOn).add (hR.mul hM.continuousOn)⟩
  · exact ⟨hP.continuousOn.div hR (fun v hv => originalGraphRoot_ne_zero i hs v.1 hv.2),
      ((hM.continuousOn.mul hR).sub (hP.continuousOn.mul hD)).div (hR.pow 2)
        (fun v hv => pow_ne_zero 2 (originalGraphRoot_ne_zero i hs v.1 hv.2))⟩

theorem originalGraphPeriod_constant (reciprocal : Bool) {s : ℂ}
    (hs : 0 < s.im) (l q : ℝ) :
    note9TopPeriod reciprocal s l = note9TopPeriod reciprocal s q :=
  actualCompactPiecesVariation_constant
    (F := fun i => note9Form reciprocal i s) (G := fun i => note9FormL reciprocal i s)
    (B := fun i => note9Flux reciprocal i s)
    (fun i => (originalGraphForms_continuousOn reciprocal i hs).1)
    (fun i => (originalGraphForms_continuousOn reciprocal i hs).2)
    (fun i x _p hp => originalGraphForm_L_hasDerivAt reciprocal i hs x hp)
    (fun i x _p hp => originalGraphFlux_P_hasDerivAt reciprocal i hs x hp)
    (note9Flux_sum_zero reciprocal s) l q

lemma originalRealRoot_ne_zero {s : ℂ} (hs : 0 < s.im) (x : ℝ) :
    -sqrt (nativeCubic (x : ℂ) s) ≠ 0 := by
  intro he
  have hh := congrArg Complex.im (lowerSqrt_square (nativeCubic (x : ℂ) s))
  have hz : sqrt (nativeCubic (x : ℂ) s) = 0 := neg_eq_zero.mp he
  rw [hz, zero_pow (by norm_num), zero_im, note9Real_cubic_im] at hh
  linarith [hs]

lemma originalRealForm_continuous (reciprocal : Bool) {s : ℂ} (hs : 0 < s.im) :
    Continuous (note9RealForm reciprocal s) := by
  have hq : Continuous (fun x : ℝ => nativeCubic (x : ℂ) s) := by
    unfold nativeCubic
    fun_prop
  have hr : Continuous (fun x : ℝ => -sqrt (nativeCubic (x : ℂ) s)) := by
    apply Continuous.neg
    exact continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_sqrt (Or.inr
        (by rw [note9Real_cubic_im]; exact hs.ne'))).comp hq.continuousAt
  cases reciprocal
  · exact hr
  · exact continuous_const.div hr (originalRealRoot_ne_zero hs)

lemma originalGraph_initial_integral (reciprocal : Bool) {s : ℂ} (hs : 0 < s.im) :
    note9TopPeriod reciprocal s 0 = ∫ x : ℝ in (-6 : ℝ)..6, note9RealForm reciprocal s x := by
  have hf := originalRealForm_continuous reciprocal hs
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-4)) (hf.intervalIntegrable (-4) (-3))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-3)) (hf.intervalIntegrable (-3) (-7 / 3))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-7 / 3)) (hf.intervalIntegrable (-7 / 3) (-1))
  have h4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-1)) (hf.intervalIntegrable (-1) (1 / 3))
  have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (1 / 3)) (hf.intervalIntegrable (1 / 3) 6)
  simp only [note9TopPeriod, note9_initial_piece_integral, Fin.sum_univ_succ]
  norm_num [note9X]
  norm_num at h1 h2 h3 h4 h5
  linear_combination h1 + h2 + h3 + h4 + h5


def lowerHalfDiskPeriod (s : ℂ) : ℂ :=
  (∫ x : ℝ in (-6 : ℝ)..6, -sqrt (nativeCubic (x : ℂ) s)) +
    ∫ t : ℝ in (0 : ℝ)..1, expandedForm false true s 1 t

/-- The complete old Omega is retained; the original literal J, not a different PF solution. -/
theorem originalJ_eq_lowerHalfDisk {s : ℂ} (hs : s ∈ note9FullDomain) :
    positiveNote9Period s = lowerHalfDiskPeriod s := by
  rw [positiveNote9Period_eq, note9_cyclic_base_J, note9FullPeriod,
    originalGraphPeriod_constant false hs.1 1 0, originalGraph_initial_integral false hs.1]
  rfl

lemma original_roots_norm {s : ℂ} (hs : s ∈ note9FullDomain) :
    ‖nativeRoot1 s‖ < 4 ∧ ‖nativeRoot2 s‖ < 4 ∧ ‖nativeRoot3 s‖ < 4 :=
  ⟨nativeCubic_root_norm_lt_four hs.2 (cardanoRoot_equation 2 hs.1),
    nativeCubic_root_norm_lt_four hs.2 (cardanoRoot_equation 1 hs.1),
    nativeCubic_root_norm_lt_four hs.2 (cardanoRoot_equation 0 hs.1)⟩

lemma triple_near_one {a b c : ℂ} (ha : ‖a - 1‖ ≤ 1 / 8)
    (hb : ‖b - 1‖ ≤ 1 / 8) (hc : ‖c - 1‖ ≤ 1 / 8) : ‖a * b * c - 1‖ < 1 / 2 := by
  have hab : ‖a * b - 1‖ ≤ 17 / 64 := by
    have he : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
    rw [he]
    have h1 := norm_add_le ((a - 1) * (b - 1) + (a - 1)) (b - 1)
    have h2 := norm_add_le ((a - 1) * (b - 1)) (a - 1)
    rw [norm_mul] at h2
    have h3 := mul_le_mul ha hb (norm_nonneg (b - 1)) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith
  have hcn : ‖c‖ ≤ 9 / 8 := by
    have hh := norm_sub_norm_le c (1 : ℂ)
    norm_num at hh
    linarith
  have he : a * b * c - 1 = (a * b - 1) * c + (c - 1) := by ring
  rw [he]
  have hh := norm_add_le ((a * b - 1) * c) (c - 1)
  rw [norm_mul] at hh
  have hp := mul_le_mul hab hcn (norm_nonneg c) (by norm_num : (0 : ℝ) ≤ 17 / 64)
  linarith

/-- The negative ordinary branch at the fixed positive point is proved by actual
root bounds, independently of a desired value of J or its Frobenius coefficient. -/
lemma rootCutRoot_at_hundred_re_neg {s : ℂ} (hs : s ∈ note9FullDomain) :
    (rootCutRoot s 100).re < 0 := by
  have hr := original_roots_norm hs
  have hcomp (r : ℂ) (hn : ‖r‖ < 4) : ‖r / 100‖ < 1 / 25 := by
    rw [norm_div]
    norm_num
    linarith
  have hR3 := hcomp _ hr.2.2
  have hR2 := hcomp _ hr.2.1
  have hd : 96 < ‖(100 : ℂ) - nativeRoot3 s‖ := by
    have hh := norm_sub_norm_le (100 : ℂ) (nativeRoot3 s)
    norm_num at hh
    linarith [hr.2.2]
  have hdn : (100 : ℂ) - nativeRoot3 s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : ‖rootCutRatio s 100 - 1‖ < 1 / 8 := by
    have he : rootCutRatio s 100 - 1 =
        (nativeRoot3 s - nativeRoot1 s) / (100 - nativeRoot3 s) := by
      unfold rootCutRatio
      field_simp [hdn]
      ring
    rw [he, norm_div]
    apply (div_lt_iff₀ (by linarith : 0 < ‖(100 : ℂ) - nativeRoot3 s‖)).mpr
    have hh := norm_sub_le (nativeRoot3 s) (nativeRoot1 s)
    linarith [hr.1, hr.2.2]
  have hzR : 0 < (1 - nativeRoot2 s / 100).re := by
    have hh := (abs_le.mp (abs_re_le_norm (nativeRoot2 s / 100))).2
    simp only [sub_re, one_re]
    linarith
  have hreal : sqrt ((100 : ℂ) - nativeRoot2 s) =
      10 * sqrt (1 - nativeRoot2 s / 100) := by
    apply eq_of_square_of_re_pos
    · rw [mul_pow, lowerSqrt_square, lowerSqrt_square]
      ring
    · apply lowerSqrt_re_pos_of_re_pos
      have hh := (abs_le.mp (abs_re_le_norm (nativeRoot2 s))).2
      norm_num
      linarith [hr.2.1]
    · have hp := lowerSqrt_re_pos_of_re_pos hzR
      simpa using mul_pos (by norm_num : (0 : ℝ) < 10) hp
  let F : ℂ := (1 - nativeRoot3 s / 100) * sqrt (rootCutRatio s 100) *
    sqrt (1 - nativeRoot2 s / 100)
  have hF : ‖F - 1‖ < 1 / 2 := by
    apply triple_near_one
    · simpa using hR3.le.trans (by norm_num : (1 / 25 : ℝ) ≤ 1 / 8)
    · exact (sqrt_distance_one _).trans hq.le
    · have hh := sqrt_distance_one (1 - nativeRoot2 s / 100)
      apply hh.trans
      simpa using hR2.le.trans (by norm_num : (1 / 25 : ℝ) ≤ 1 / 8)
  have hFre : 0 < F.re := by
    have hh := (abs_le.mp (abs_re_le_norm (F - 1))).1
    simp only [sub_re, one_re] at hh
    linarith
  have he : rootCutRoot s 100 = ((-1000 / Real.sqrt 3 : ℝ) : ℂ) * F := by
    unfold rootCutRoot
    rw [hreal]
    dsimp [F]
    push_cast
    ring
  rw [he]
  simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hFre

lemma rootCutRoot_at_hundred {s : ℂ} (hs : s ∈ note9FullDomain) :
    rootCutRoot s 100 = -sqrt (nativeCubic 100 s) := by
  have hu : (100 : ℂ) - nativeRoot3 s ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    norm_num at hh
    linarith [(original_roots_norm hs).2.2]
  have hh := eq_of_square_of_re_pos
    (r := -rootCutRoot s 100) (q := sqrt (nativeCubic 100 s))
    (by rw [neg_sq, rootCutRoot_square hs.1 hu, lowerSqrt_square])
    (by simpa using neg_pos.mpr (rootCutRoot_at_hundred_re_neg hs))
    (lowerSqrt_re_pos_of_im_pos (by
      change 0 < (nativeCubic ((100 : ℝ) : ℂ) s).im
      rw [note9Real_cubic_im]
      exact hs.1))
  exact neg_eq_iff_eq_neg.mp hh

lemma real_not_rootSegment {s : ℂ} (hs : 0 < s.im) (x : ℝ) :
    (x : ℂ) ∉ rootSegmentSet s := by
  rintro ⟨t, ht, he⟩
  have hh := rootSegmentPoint_im_neg hs ht
  rw [he, Complex.ofReal_im] at hh
  linarith

lemma rootCutRoot_on_real {s : ℂ} (hs : s ∈ note9FullDomain) (x : ℝ) :
    rootCutRoot s (x : ℂ) = -sqrt (nativeCubic (x : ℂ) s) := by
  let F : ℝ → ℂ := fun x => rootCutRoot s (x : ℂ)
  let G : ℝ → ℂ := fun x => -sqrt (nativeCubic (x : ℂ) s)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (rootCutRoot_analytic hs.1 ⟨by norm_num, real_not_rootSegment hs.1 t⟩).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt
  have hG : Continuous G := by
    exact (continuous_iff_continuousAt.mpr fun t =>
      (Complex.differentiableAt_sqrt (Or.inr (by
        rw [note9Real_cubic_im]; exact hs.1.ne'))).continuousAt.comp
          (f := fun t : ℝ => nativeCubic (t : ℂ) s) (by unfold nativeCubic; fun_prop)).neg
  have hn (t : ℝ) : G t ≠ 0 := by
    intro he
    have hh := lowerSqrt_square (nativeCubic (t : ℂ) s)
    have hz : sqrt (nativeCubic (t : ℂ) s) = 0 := neg_eq_zero.mp he
    rw [hz, zero_pow (by norm_num)] at hh
    have hi := congrArg Complex.im hh
    rw [zero_im, note9Real_cubic_im] at hi
    linarith [hs.1]
  have hm : MapsTo (fun t => F t / G t) univ ({1, -1} : Set ℂ) := by
    intro t _
    have hsquare : F t ^ 2 = G t ^ 2 := by
      rw [show G t ^ 2 = nativeCubic (t : ℂ) s by dsimp [G]; rw [neg_sq, lowerSqrt_square]]
      exact rootCutRoot_square hs.1 (rootCut_ne_r3 (real_not_rootSegment hs.1 t))
    have he : (F t / G t) ^ 2 = 1 := by
      rw [div_pow, hsquare, div_self (pow_ne_zero 2 (hn t))]
    simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp he
  have he := isPreconnected_univ.constant_of_mapsTo
    ((Set.finite_singleton (-1 : ℂ)).insert 1).isDiscrete
    (hF.div hG hn).continuousOn hm (mem_univ x) (mem_univ (100 : ℝ))
  have hb : F 100 = G 100 := rootCutRoot_at_hundred hs
  change F x / G x = F 100 / G 100 at he
  rw [hb, div_self (hn 100)] at he
  exact (div_eq_one_iff_eq (hn x)).mp he


lemma rootSegmentPoint_norm_lt_four {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖rootSegmentPoint s t‖ < 4 := by
  have he : rootSegmentPoint s t = (1 - t : ℝ) • nativeRoot3 s + t • nativeRoot1 s := by
    dsimp [rootSegmentPoint, segmentScale]
    push_cast
    ring
  rw [he]
  have hh := norm_add_le ((1 - t : ℝ) • nativeRoot3 s) (t • nativeRoot1 s)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t), abs_of_nonneg ht.1] at hh
  have hr := original_roots_norm hs
  have hp := mul_le_mul_of_nonneg_left hr.1.le ht.1
  have hq := mul_le_mul_of_nonneg_left hr.2.2.le (by linarith [ht.2] : 0 ≤ 1 - t)
  by_cases hz : t = 1
  · subst t
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact hr.1
  · have hq' := mul_lt_mul_of_pos_left hr.2.2 (by grind : 0 < 1 - t)
    linarith

lemma terminal_arc_off_segment {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ) :
    expandedArc 1 p ∉ rootSegmentSet s := by
  rintro ⟨t, ht, he⟩
  have hh := rootSegmentPoint_norm_lt_four hs ht
  rw [he, terminal_arc_norm] at hh
  norm_num at hh

lemma rootCutRoot_on_terminal {s : ℂ} (hs : s ∈ note9FullDomain) :
    EqOn (fun p => rootCutRoot s (expandedArc 1 p)) (expandedArcRoot s 1) (Icc 0 1) := by
  apply continuous_square_root_unique
  · intro p hp
    exact ((rootCutRoot_analytic hs.1 ⟨terminal_arc_im_nonpos hp,
      terminal_arc_off_segment hs p⟩).continuousAt.comp
        (f := fun p => expandedArc 1 p)
        (by unfold expandedArc lowerArcPhase; fun_prop)).continuousWithinAt
  · exact fun p _ => (terminal_root_time_differentiable hs p).continuousAt.continuousWithinAt
  · exact fun p _ => terminal_root_ne_zero hs p
  · intro p hp
    rw [rootCutRoot_square hs.1 (rootCut_ne_r3 (terminal_arc_off_segment hs p)),
      expandedArcRoot_square]
  · rw [← (terminal_root_glue hs).1]
    have hA : expandedArc 1 0 = (6 : ℂ) := by
      simp [terminal_arc_formula, lowerArcPhase]
    have hL : expandedLine 1 1 = (6 : ℂ) := by
      norm_num [expandedLine, expandedA, expandedB, contourWeight_one]
    rw [hA, expandedLineRoot, hL]
    exact rootCutRoot_on_real hs 6

/-- The two original outer pieces really use the explicit segment-cut sheet. -/
lemma originalJ_eq_cutOuter {s : ℂ} (hs : s ∈ note9FullDomain) :
    positiveNote9Period s =
      (∫ x : ℝ in (-6 : ℝ)..6, rootCutRoot s (x : ℂ)) +
      ∫ t : ℝ in (0 : ℝ)..1,
        rootCutRoot s (expandedArc 1 t) * expandedPieceP true 1 t := by
  rw [originalJ_eq_lowerHalfDisk hs]
  unfold lowerHalfDiskPeriod
  congr 1
  · apply intervalIntegral.integral_congr
    intro x _
    exact (rootCutRoot_on_real hs x).symm
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    change expandedArcRoot s 1 t * expandedPieceP true 1 t = _
    rw [(rootCutRoot_on_terminal hs ht').symm]


/-- Thin finite-piece FTC for a genuine holomorphic scalar integrand. All range
conditions will be proved for the actual ribbon, rather than postulated. -/
lemma holomorphic_finite_variation {ι : Type*} [Fintype ι]
    {R : ℂ → ℂ} {u up ul ulp : ι → ℝ → ℝ → ℂ}
    (hu : ∀ i, Continuous (fun v : ℝ × ℝ => u i v.1 v.2))
    (hup : ∀ i, Continuous (fun v : ℝ × ℝ => up i v.1 v.2))
    (hul : ∀ i, Continuous (fun v : ℝ × ℝ => ul i v.1 v.2))
    (hulp : ∀ i, Continuous (fun v : ℝ × ℝ => ulp i v.1 v.2))
    (hR : ∀ i l p, p ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ R (u i l p))
    (hdL : ∀ i l p, p ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun y => u i y p) (ul i l p) l)
    (hdP : ∀ i l p, p ∈ Icc (0 : ℝ) 1 → HasDerivAt (u i l) (up i l p) p)
    (hdLP : ∀ i l p, p ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun y => up i y p) (ulp i l p) l)
    (hdPL : ∀ i l p, p ∈ Icc (0 : ℝ) 1 → HasDerivAt (ul i l) (ulp i l p) p)
    (hc : ∀ l, ∑ i, (R (u i l 1) * ul i l 1 - R (u i l 0) * ul i l 0) = 0)
    (l k : ℝ) :
    (∑ i, ∫ p : ℝ in (0 : ℝ)..1, R (u i l p) * up i l p) =
      ∑ i, ∫ p : ℝ in (0 : ℝ)..1, R (u i k p) * up i k p := by
  have hcont (i : ι) : ContinuousOn (fun v : ℝ × ℝ => R (u i v.1 v.2))
      (univ ×ˢ Icc (0 : ℝ) 1) := fun v hv =>
    ((hR i v.1 v.2 hv.2).continuousAt.comp
      (f := fun v : ℝ × ℝ => u i v.1 v.2) (hu i).continuousAt).continuousWithinAt
  have hdercont (i : ι) : ContinuousOn (fun v : ℝ × ℝ => deriv R (u i v.1 v.2))
      (univ ×ˢ Icc (0 : ℝ) 1) := fun v hv =>
    ((hR i v.1 v.2 hv.2).deriv.continuousAt.comp
      (f := fun v : ℝ × ℝ => u i v.1 v.2) (hu i).continuousAt).continuousWithinAt
  have hdRL (i : ι) (l p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => R (u i y p)) (deriv R (u i l p) * ul i l p) l := by
    have hf := (hR i l p hp).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hh := hf.comp_hasDerivAt l (hdL i l p hp)
    convert hh using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have hdRP (i : ι) (l p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => R (u i l y)) (deriv R (u i l p) * up i l p) p := by
    have hf := (hR i l p hp).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hh := hf.comp_hasDerivAt p (hdP i l p hp)
    convert hh using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  apply actualCompactPiecesVariation_constant
    (F := fun i l p => R (u i l p) * up i l p) (G := fun i l p =>
    deriv R (u i l p) * ul i l p * up i l p + R (u i l p) * ulp i l p)
    (B := fun i l p => R (u i l p) * ul i l p)
  · exact fun i => (hcont i).mul (hup i).continuousOn
  · exact fun i => (((hdercont i).mul (hul i).continuousOn).mul
      (hup i).continuousOn).add ((hcont i).mul (hulp i).continuousOn)
  · exact fun i l p hp => (hdRL i l p hp).mul (hdLP i l p hp)
  · intro i l p hp
    convert (hdRP i l p hp).mul (hdPL i l p hp) using 1
    ring
  · exact hc


/-- The three genuine vertical cut-ribbon pieces. The x-coordinate is inherited
from the original semicircle, not a new loop with a postulated winding number. -/
def ribbonAbscissa (s : ℂ) : Fin 4 → ℝ := ![-6, (nativeRoot1 s).re, (nativeRoot3 s).re, 6]
def ribbonOrdinate (s : ℂ) : Fin 4 → ℝ := ![0, (nativeRoot1 s).im, (nativeRoot3 s).im, 0]
def ribbonAngle (s : ℂ) (i : Fin 4) : ℝ := Real.arccos (ribbonAbscissa s i / 6)
def ribbonTheta (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  ribbonAngle s i.castSucc + (ribbonAngle s i.succ - ribbonAngle s i.castSucc) * p
def ribbonX (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ := 6 * Real.cos (ribbonTheta s i p)
def ribbonLambda (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  (ribbonX s i p - ribbonAbscissa s i.castSucc) /
    (ribbonAbscissa s i.succ - ribbonAbscissa s i.castSucc)
def ribbonGraph (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  (1 - ribbonLambda s i p) * ribbonOrdinate s i.castSucc +
    ribbonLambda s i p * ribbonOrdinate s i.succ
def ribbonBump (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ := 36 - ribbonX s i p ^ 2

def ribbonEpsilon (s : ℂ) : ℝ :=
  min (1 / 1000) (min (-(nativeRoot1 s).im) (-(nativeRoot3 s).im) / 1000)

def ribbonBaseline (upper : Bool) (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  if upper then 0 else -6 * Real.sin (ribbonTheta s i p)
def ribbonTarget (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (p : ℝ) : ℝ :=
  ribbonGraph s i p + (if upper then e else -e) * ribbonBump s i p

def ribbonHeight (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (l p : ℝ) : ℝ :=
  (1 - contourWeight l) * ribbonBaseline upper s i p +
    contourWeight l * ribbonTarget upper s e i p

def ribbonCoordinate (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (l p : ℝ) : ℂ :=
  (ribbonX s i p : ℂ) + I * (ribbonHeight upper s e i l p : ℂ)

lemma ribbonAbscissa_bounds {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 4) :
    -6 ≤ ribbonAbscissa s i ∧ ribbonAbscissa s i ≤ 6 := by
  have hr := original_roots_norm hs
  have h1 := abs_re_le_norm (nativeRoot1 s)
  have h3 := abs_re_le_norm (nativeRoot3 s)
  have h1' := abs_le.mp h1
  have h3' := abs_le.mp h3
  fin_cases i <;> norm_num [ribbonAbscissa] <;> constructor <;> linarith

lemma ribbonAbscissa_step {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ribbonAbscissa s i.castSucc < ribbonAbscissa s i.succ := by
  have hr := original_roots_norm hs
  have hl := nativeRoots_locations hs.1
  have h1 := abs_le.mp (abs_re_le_norm (nativeRoot1 s))
  have h3 := abs_le.mp (abs_re_le_norm (nativeRoot3 s))
  fin_cases i <;> norm_num [ribbonAbscissa] <;> linarith [hl.2.1, hl.2.2.2.2]

lemma ribbonAngle_cos {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 4) :
    6 * Real.cos (ribbonAngle s i) = ribbonAbscissa s i := by
  rw [ribbonAngle, Real.cos_arccos (by linarith [(ribbonAbscissa_bounds hs i).1])
    (by linarith [(ribbonAbscissa_bounds hs i).2])]
  ring

lemma ribbonAngle_step {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ribbonAngle s i.succ < ribbonAngle s i.castSucc := by
  apply Real.arccos_lt_arccos
  · linarith [(ribbonAbscissa_bounds hs i.castSucc).1]
  · linarith [ribbonAbscissa_step hs i]
  · linarith [(ribbonAbscissa_bounds hs i.succ).2]

lemma ribbonTheta_range {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ribbonAngle s i.succ ≤ ribbonTheta s i p ∧
      ribbonTheta s i p ≤ ribbonAngle s i.castSucc := by
  have ha := ribbonAngle_step hs i
  dsimp [ribbonTheta]
  constructor <;> nlinarith [hp.1, hp.2]

lemma ribbonTheta_mem {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ribbonTheta s i p ∈ Icc 0 Real.pi := by
  have hh := ribbonTheta_range hs i hp
  exact ⟨le_trans (Real.arccos_nonneg _) hh.1,
    le_trans hh.2 (Real.arccos_le_pi _)⟩

lemma ribbonX_range {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ribbonAbscissa s i.castSucc ≤ ribbonX s i p ∧
      ribbonX s i p ≤ ribbonAbscissa s i.succ := by
  have ht := ribbonTheta_range hs i hp
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (ribbonTheta_mem hs i hp).1
    (Real.arccos_le_pi _) ht.2
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    (ribbonTheta_mem hs i hp).2 ht.1
  change Real.cos (ribbonAngle s i.castSucc) ≤ Real.cos (ribbonTheta s i p) at h1
  change Real.cos (ribbonTheta s i p) ≤ Real.cos (ribbonAngle s i.succ) at h2
  dsimp only [ribbonX]
  have he1 := ribbonAngle_cos hs i.castSucc
  have he2 := ribbonAngle_cos hs i.succ
  constructor <;> linarith

lemma ribbonLambda_mem {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ribbonLambda s i p ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr (ribbonAbscissa_step hs i)
  have hx := ribbonX_range hs i hp
  constructor
  · exact div_nonneg (sub_nonneg.mpr hx.1) hd.le
  · exact (div_le_one hd).mpr (by linarith [hx.2])

lemma ribbonX_endpoints {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ribbonX s i 0 = ribbonAbscissa s i.castSucc ∧
      ribbonX s i 1 = ribbonAbscissa s i.succ := by
  simp only [ribbonX, ribbonTheta, mul_zero, add_zero, mul_one, add_sub_cancel]
  exact ⟨ribbonAngle_cos hs i.castSucc, ribbonAngle_cos hs i.succ⟩

lemma ribbonGraph_endpoints {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ribbonGraph s i 0 = ribbonOrdinate s i.castSucc ∧
      ribbonGraph s i 1 = ribbonOrdinate s i.succ := by
  have hn := (sub_pos.mpr (ribbonAbscissa_step hs i)).ne'
  simp only [ribbonGraph, ribbonLambda, (ribbonX_endpoints hs i).1,
    (ribbonX_endpoints hs i).2, sub_self, zero_div, sub_zero, one_mul,
    zero_mul, add_zero, div_self hn, sub_self, zero_add]
  exact ⟨trivial, trivial⟩

lemma ribbonEpsilon_pos {s : ℂ} (hs : 0 < s.im) : 0 < ribbonEpsilon s := by
  have hl := nativeRoots_locations hs
  exact lt_min (by norm_num) (div_pos (lt_min (neg_pos.mpr hl.1)
    (neg_pos.mpr hl.2.2.2.1)) (by norm_num))

lemma ribbonEpsilon_bounds {s : ℂ} {e : ℝ} (he : e ≤ ribbonEpsilon s) :
    e ≤ 1 / 1000 ∧ 1000 * e ≤ -(nativeRoot1 s).im ∧
      1000 * e ≤ -(nativeRoot3 s).im := by
  have hh := le_trans he (min_le_right (1 / 1000 : ℝ)
    (min (-(nativeRoot1 s).im) (-(nativeRoot3 s).im) / 1000))
  have h1 : min (-(nativeRoot1 s).im) (-(nativeRoot3 s).im) ≤ -(nativeRoot1 s).im :=
    min_le_left _ _
  have h3 : min (-(nativeRoot1 s).im) (-(nativeRoot3 s).im) ≤ -(nativeRoot3 s).im :=
    min_le_right _ _
  exact ⟨le_trans he (min_le_left _ _), by linarith, by linarith⟩


lemma ribbonX_affine {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) (p : ℝ) :
    ribbonX s i p = ribbonAbscissa s i.castSucc +
      (ribbonAbscissa s i.succ - ribbonAbscissa s i.castSucc) * ribbonLambda s i p := by
  unfold ribbonLambda
  field_simp [(sub_pos.mpr (ribbonAbscissa_step hs i)).ne']
  ring

lemma ribbonBump_bounds (s : ℂ) (i : Fin 3) (p : ℝ) :
    0 ≤ ribbonBump s i p ∧ ribbonBump s i p ≤ 36 := by
  have hh := Real.sin_sq_add_cos_sq (ribbonTheta s i p)
  dsimp [ribbonBump, ribbonX]
  constructor <;> nlinarith [sq_nonneg (Real.sin (ribbonTheta s i p)),
    sq_nonneg (Real.cos (ribbonTheta s i p))]

lemma ribbonGraph_nonpos {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ribbonGraph s i p ≤ 0 := by
  have hl := nativeRoots_locations hs.1
  have hy (j : Fin 4) : ribbonOrdinate s j ≤ 0 := by
    fin_cases j <;> norm_num [ribbonOrdinate] <;> linarith [hl.1, hl.2.2.2.1]
  have ht := ribbonLambda_mem hs i hp
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (hy i.castSucc))
    (mul_nonpos_of_nonneg_of_nonpos ht.1 (hy i.succ))

lemma ribbonTarget_nonpos {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ribbonTarget upper s e i p ≤ 0 := by
  have hb := ribbonBump_bounds s i p
  have hl := ribbonLambda_mem hs i hp
  have hg := ribbonGraph_nonpos hs i hp
  have he' := ribbonEpsilon_bounds he
  cases upper
  · change ribbonGraph s i p + -e * ribbonBump s i p ≤ 0
    nlinarith
  · change ribbonGraph s i p + e * ribbonBump s i p ≤ 0
    let x := ribbonX s i p
    let a := ribbonLambda s i p
    have hx := ribbonX_affine hs i p
    have hxrange := ribbonX_range hs i hp
    have hx0 : -6 ≤ x ∧ x ≤ 6 := ⟨le_trans (ribbonAbscissa_bounds hs i.castSucc).1
      hxrange.1, le_trans hxrange.2 (ribbonAbscissa_bounds hs i.succ).2⟩
    have hr := original_roots_norm hs
    have h1 := abs_le.mp (abs_re_le_norm (nativeRoot1 s))
    have h3 := abs_le.mp (abs_re_le_norm (nativeRoot3 s))
    have hx1 : (nativeRoot1 s).re + 6 ≤ 10 := by linarith [hr.1]
    have hx3 : 6 - (nativeRoot3 s).re ≤ 10 := by linarith [hr.2.2]
    fin_cases i
    · change ribbonGraph s 0 p + e * ribbonBump s 0 p ≤ 0
      have heq : ribbonBump s 0 p = a * ((nativeRoot1 s).re + 6) * (6 - x) := by
        change 36 - x ^ 2 = _
        change x = -6 + ((nativeRoot1 s).re - -6) * a at hx
        rw [hx]
        ring
      have hd0 : 0 ≤ (nativeRoot1 s).re + 6 := by linarith [hr.1]
      have hsmall : e * ((nativeRoot1 s).re + 6) * (6 - x) ≤ 120 * e := by
        have hq := mul_le_mul hx1 (show 6 - x ≤ 12 by linarith [hx0.1])
          (by linarith [hx0.2] : 0 ≤ 6 - x) (by norm_num : (0 : ℝ) ≤ 10)
        have hm := mul_le_mul_of_nonneg_left hq he0
        nlinarith
      have hn : (nativeRoot1 s).im + e * ((nativeRoot1 s).re + 6) * (6 - x) ≤ 0 := by
        nlinarith [he'.2.1]
      have hm := mul_nonpos_of_nonneg_of_nonpos hl.1 hn
      rw [heq]
      change (1 - a) * 0 + a * (nativeRoot1 s).im +
        e * (a * ((nativeRoot1 s).re + 6) * (6 - x)) ≤ 0
      nlinarith
    · change ribbonGraph s 1 p + e * ribbonBump s 1 p ≤ 0
      have h1' := mul_le_mul_of_nonneg_left he'.2.1
        (show 0 ≤ 1 - a by exact sub_nonneg.mpr hl.2)
      have h3' := mul_le_mul_of_nonneg_left he'.2.2 hl.1
      change a * (1000 * e) ≤ a * -(nativeRoot3 s).im at h3'
      have heB := mul_le_mul_of_nonneg_left hb.2 he0
      change e * ribbonBump s 1 p ≤ e * 36 at heB
      change (1 - a) * (nativeRoot1 s).im + a * (nativeRoot3 s).im +
        e * ribbonBump s 1 p ≤ 0
      nlinarith
    · change ribbonGraph s 2 p + e * ribbonBump s 2 p ≤ 0
      have heq : ribbonBump s 2 p = (1 - a) * (6 - (nativeRoot3 s).re) * (x + 6) := by
        change 36 - x ^ 2 = _
        change x = (nativeRoot3 s).re + (6 - (nativeRoot3 s).re) * a at hx
        rw [hx]
        ring
      have hsmall : e * (6 - (nativeRoot3 s).re) * (x + 6) ≤ 120 * e := by
        have hq := mul_le_mul hx3 (show x + 6 ≤ 12 by linarith [hx0.2])
          (by linarith [hx0.1] : 0 ≤ x + 6) (by norm_num : (0 : ℝ) ≤ 10)
        have hm := mul_le_mul_of_nonneg_left hq he0
        nlinarith
      have hn : (nativeRoot3 s).im + e * (6 - (nativeRoot3 s).re) * (x + 6) ≤ 0 := by
        nlinarith [he'.2.2]
      have hm := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 1 - a from sub_nonneg.mpr hl.2) hn
      rw [heq]
      change (1 - a) * (nativeRoot3 s).im + a * 0 +
        e * ((1 - a) * (6 - (nativeRoot3 s).re) * (x + 6)) ≤ 0
      nlinarith

lemma ribbonCoordinate_im_nonpos {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (ribbonCoordinate upper s e i l p).im ≤ 0 := by
  have hb : ribbonBaseline upper s i p ≤ 0 := by
    cases upper
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Real.sin_nonneg_of_mem_Icc (ribbonTheta_mem hs i hp))
    · exact le_rfl
  have ht := ribbonTarget_nonpos hs he0 he upper i hp
  have hw := contourWeight_mem l
  simp only [ribbonCoordinate, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    zero_mul, one_mul, zero_add]
  change (1 - contourWeight l) * ribbonBaseline upper s i p +
    contourWeight l * ribbonTarget upper s e i p ≤ 0
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hw.2]) hb)
    (mul_nonpos_of_nonneg_of_nonpos hw.1 ht)


lemma rootSegmentPoint_re (s : ℂ) (t : ℝ) :
    (rootSegmentPoint s t).re = (1 - t) * (nativeRoot3 s).re + t * (nativeRoot1 s).re := by
  simp only [rootSegmentPoint, segmentScale, sub_re, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero]
  ring

lemma rootSegmentPoint_im (s : ℂ) (t : ℝ) :
    (rootSegmentPoint s t).im = (1 - t) * (nativeRoot3 s).im + t * (nativeRoot1 s).im := by
  simp only [rootSegmentPoint, segmentScale, sub_im, mul_im, ofReal_re, ofReal_im,
    mul_zero, zero_add]
  ring

lemma ribbonGraph_on_segment_abscissa {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : ribbonX s i p = (rootSegmentPoint s t).re) :
    ribbonGraph s i p = (rootSegmentPoint s t).im := by
  have hr := ribbonX_range hs i hp
  have ha := segmentScale_re hs.1
  change 2 < (nativeRoot3 s).re - (nativeRoot1 s).re at ha
  rw [rootSegmentPoint_re] at hx
  fin_cases i
  · change ribbonX s 0 p = (1 - t) * (nativeRoot3 s).re + t * (nativeRoot1 s).re at hx
    change ribbonGraph s 0 p = (rootSegmentPoint s t).im
    have hr' : ribbonX s 0 p ≤ (nativeRoot1 s).re := hr.2
    have ht1 : t = 1 := by nlinarith [ht.2]
    subst t
    have hx1 : ribbonX s 0 p = (nativeRoot1 s).re := by simpa using hx
    have hn : (nativeRoot1 s).re - -6 ≠ 0 := by
      exact (sub_pos.mpr (ribbonAbscissa_step hs 0)).ne'
    change (1 - (ribbonX s 0 p - -6) / ((nativeRoot1 s).re - -6)) * 0 +
      (ribbonX s 0 p - -6) / ((nativeRoot1 s).re - -6) * (nativeRoot1 s).im = _
    rw [hx1, div_self hn, rootSegmentPoint_im]
    ring
  · change ribbonX s 1 p = (1 - t) * (nativeRoot3 s).re + t * (nativeRoot1 s).re at hx
    change ribbonGraph s 1 p = (rootSegmentPoint s t).im
    have hlam : ribbonLambda s 1 p = 1 - t := by
      unfold ribbonLambda
      change (ribbonX s 1 p - (nativeRoot1 s).re) /
        ((nativeRoot3 s).re - (nativeRoot1 s).re) = 1 - t
      rw [hx]
      field_simp [(by linarith : (nativeRoot3 s).re - (nativeRoot1 s).re ≠ 0)]
      ring
    rw [ribbonGraph, hlam, rootSegmentPoint_im]
    norm_num [ribbonOrdinate]
    ring
  · change ribbonX s 2 p = (1 - t) * (nativeRoot3 s).re + t * (nativeRoot1 s).re at hx
    change ribbonGraph s 2 p = (rootSegmentPoint s t).im
    have hr' : (nativeRoot3 s).re ≤ ribbonX s 2 p := hr.1
    have ht0 : t = 0 := by nlinarith [ht.1]
    subst t
    have hx3 : ribbonX s 2 p = (nativeRoot3 s).re := by simpa using hx
    simp only [ribbonGraph, ribbonLambda]
    norm_num [ribbonAbscissa, ribbonOrdinate, rootSegmentPoint_im, hx3]

lemma ribbonBaseline_relative_segment {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : ribbonX s i p = (rootSegmentPoint s t).re) :
    ribbonBaseline false s i p < (rootSegmentPoint s t).im ∧
      (rootSegmentPoint s t).im < ribbonBaseline true s i p := by
  have hn := rootSegmentPoint_norm_lt_four hs ht
  have hn0 := norm_nonneg (rootSegmentPoint s t)
  have hnS := Complex.normSq_eq_norm_sq (rootSegmentPoint s t)
  rw [Complex.normSq_apply] at hnS
  have hxS : (rootSegmentPoint s t).re ^ 2 < 16 := by
    nlinarith [sq_nonneg (rootSegmentPoint s t).im]
  have hy : -4 < (rootSegmentPoint s t).im := by
    have hh := (abs_le.mp (abs_im_le_norm (rootSegmentPoint s t))).1
    linarith
  have hcircle : ribbonX s i p ^ 2 + (-6 * Real.sin (ribbonTheta s i p)) ^ 2 = 36 := by
    dsimp [ribbonX]
    nlinarith [Real.sin_sq_add_cos_sq (ribbonTheta s i p)]
  have hbase : -6 * Real.sin (ribbonTheta s i p) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.sin_nonneg_of_mem_Icc (ribbonTheta_mem hs i hp))
  rw [hx] at hcircle
  constructor
  · change -6 * Real.sin (ribbonTheta s i p) < _
    nlinarith
  · exact rootSegmentPoint_im_neg hs.1 ht

lemma strict_convex_combination {a b c w : ℝ} (ha : a < c) (hb : b < c)
    (hw : w ∈ Icc (0 : ℝ) 1) : (1 - w) * a + w * b < c := by
  by_cases he : w = 1
  · subst w
    simpa using hb
  · have h1 := mul_pos (show 0 < 1 - w by grind) (sub_pos.mpr ha)
    have h2 := mul_nonneg hw.1 (sub_pos.mpr hb).le
    nlinarith

lemma ribbonCoordinate_off_segment {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he : 0 < e) (upper : Bool) (i : Fin 3) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ribbonCoordinate upper s e i l p ∉ rootSegmentSet s := by
  rintro ⟨t, ht, heq⟩
  have hx : ribbonX s i p = (rootSegmentPoint s t).re := by
    have hh := congrArg Complex.re heq
    simpa only [ribbonCoordinate, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_self, add_zero] using hh.symm
  have hy : ribbonHeight upper s e i l p = (rootSegmentPoint s t).im := by
    have hh := congrArg Complex.im heq
    simpa only [ribbonCoordinate, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, zero_add] using hh.symm
  have hg := ribbonGraph_on_segment_abscissa hs i hp ht hx
  have hbase := ribbonBaseline_relative_segment hs i hp ht hx
  have hb : 0 < ribbonBump s i p := by
    have hn := rootSegmentPoint_norm_lt_four hs ht
    have hh := Complex.normSq_eq_norm_sq (rootSegmentPoint s t)
    rw [Complex.normSq_apply] at hh
    dsimp [ribbonBump]
    rw [hx]
    nlinarith [norm_nonneg (rootSegmentPoint s t), sq_nonneg (rootSegmentPoint s t).im]
  cases upper
  · have htarget : ribbonTarget false s e i p < (rootSegmentPoint s t).im := by
      change ribbonGraph s i p + -e * ribbonBump s i p < _
      rw [hg]
      nlinarith [mul_pos he hb]
    have hh := strict_convex_combination hbase.1 htarget (contourWeight_mem l)
    change ribbonHeight false s e i l p < _ at hh
    rw [hy] at hh
    exact lt_irrefl _ hh
  · have htarget : (rootSegmentPoint s t).im < ribbonTarget true s e i p := by
      change _ < ribbonGraph s i p + e * ribbonBump s i p
      rw [hg]
      linarith [mul_pos he hb]
    have hh := strict_convex_combination (neg_lt_neg hbase.2) (neg_lt_neg htarget)
      (contourWeight_mem l)
    have hh' : (rootSegmentPoint s t).im < ribbonHeight true s e i l p := by
      change _ < (1 - contourWeight l) * ribbonBaseline true s i p +
        contourWeight l * ribbonTarget true s e i p
      linarith
    rw [hy] at hh'
    exact lt_irrefl _ hh'

lemma ribbonCoordinate_analytic {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (rootCutRoot s) (ribbonCoordinate upper s e i l p) :=
  rootCutRoot_analytic hs.1 ⟨ribbonCoordinate_im_nonpos hs he0.le he upper i l hp,
    ribbonCoordinate_off_segment hs he0 upper i l hp⟩


def ribbonThetaP (s : ℂ) (i : Fin 3) : ℝ :=
  ribbonAngle s i.succ - ribbonAngle s i.castSucc
def ribbonXP (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  -6 * Real.sin (ribbonTheta s i p) * ribbonThetaP s i

def ribbonGraphP (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  (ribbonOrdinate s i.succ - ribbonOrdinate s i.castSucc) /
    (ribbonAbscissa s i.succ - ribbonAbscissa s i.castSucc) * ribbonXP s i p

def ribbonBaselineP (upper : Bool) (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  if upper then 0 else -6 * Real.cos (ribbonTheta s i p) * ribbonThetaP s i

def ribbonTargetP (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (p : ℝ) : ℝ :=
  ribbonGraphP s i p + (if upper then e else -e) * (-2 * ribbonX s i p * ribbonXP s i p)

def ribbonBaseCoordinate (upper : Bool) (s : ℂ) (i : Fin 3) (p : ℝ) : ℂ :=
  (ribbonX s i p : ℂ) + I * (ribbonBaseline upper s i p : ℂ)
def ribbonEndCoordinate (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (p : ℝ) : ℂ :=
  (ribbonX s i p : ℂ) + I * (ribbonTarget upper s e i p : ℂ)
def ribbonBaseP (upper : Bool) (s : ℂ) (i : Fin 3) (p : ℝ) : ℂ :=
  (ribbonXP s i p : ℂ) + I * (ribbonBaselineP upper s i p : ℂ)
def ribbonEndP (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (p : ℝ) : ℂ :=
  (ribbonXP s i p : ℂ) + I * (ribbonTargetP upper s e i p : ℂ)

lemma ribbonTheta_hasDerivAt (s : ℂ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonTheta s i) (ribbonThetaP s i) p := by
  have hh := ((hasDerivAt_id p).const_mul
    (ribbonAngle s i.succ - ribbonAngle s i.castSucc)).const_add (ribbonAngle s i.castSucc)
  change HasDerivAt (fun y => ribbonAngle s i.castSucc +
    (ribbonAngle s i.succ - ribbonAngle s i.castSucc) * y) _ p
  convert hh using 1
  · rfl
  · dsimp [ribbonThetaP]
    ring

lemma ribbonX_hasDerivAt (s : ℂ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonX s i) (ribbonXP s i p) p := by
  convert (ribbonTheta_hasDerivAt s i p).cos.const_mul 6 using 1
  · rfl
  · dsimp [ribbonXP]
    ring

lemma ribbonGraph_hasDerivAt (s : ℂ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonGraph s i) (ribbonGraphP s i p) p := by
  have hl : HasDerivAt (ribbonLambda s i)
      (ribbonXP s i p / (ribbonAbscissa s i.succ - ribbonAbscissa s i.castSucc)) p :=
    ((ribbonX_hasDerivAt s i p).sub_const _).div_const _
  convert (((hasDerivAt_const p (1 : ℝ)).sub hl).mul_const
    (ribbonOrdinate s i.castSucc)).add (hl.mul_const (ribbonOrdinate s i.succ)) using 1
  · funext t
    dsimp [ribbonGraph]
  · dsimp [ribbonGraphP]
    ring

lemma ribbonBaseline_hasDerivAt (upper : Bool) (s : ℂ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonBaseline upper s i) (ribbonBaselineP upper s i p) p := by
  cases upper
  · convert (ribbonTheta_hasDerivAt s i p).sin.const_mul (-6) using 1
    · rfl
    · dsimp [ribbonBaselineP]
      ring
  · exact hasDerivAt_const p 0

lemma ribbonTarget_hasDerivAt (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonTarget upper s e i) (ribbonTargetP upper s e i p) p := by
  have hb : HasDerivAt (ribbonBump s i) (-2 * ribbonX s i p * ribbonXP s i p) p := by
    convert (hasDerivAt_const p (36 : ℝ)).sub ((ribbonX_hasDerivAt s i p).pow 2) using 1
    · rfl
    · norm_num
  exact (ribbonGraph_hasDerivAt s i p).add (hb.const_mul _)

lemma ribbonBase_hasDerivAt (upper : Bool) (s : ℂ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonBaseCoordinate upper s i) (ribbonBaseP upper s i p) p :=
  (ribbonX_hasDerivAt s i p).ofReal_comp.add
    ((ribbonBaseline_hasDerivAt upper s i p).ofReal_comp.const_mul I)

lemma ribbonEnd_hasDerivAt (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonEndCoordinate upper s e i) (ribbonEndP upper s e i p) p :=
  (ribbonX_hasDerivAt s i p).ofReal_comp.add
    ((ribbonTarget_hasDerivAt upper s e i p).ofReal_comp.const_mul I)

lemma ribbonBaseP_continuous (upper : Bool) (s : ℂ) (i : Fin 3) :
    Continuous (ribbonBaseP upper s i) := by
  change Continuous (fun p => (ribbonXP s i p : ℂ) +
    I * (ribbonBaselineP upper s i p : ℂ))
  unfold ribbonBaselineP ribbonXP ribbonTheta
  split_ifs <;> fun_prop

lemma ribbonEndP_continuous (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) :
    Continuous (ribbonEndP upper s e i) := by
  change Continuous (fun p => (ribbonXP s i p : ℂ) +
    I * (ribbonTargetP upper s e i p : ℂ))
  unfold ribbonTargetP ribbonGraphP ribbonX ribbonXP ribbonTheta
  split_ifs <;> fun_prop

lemma ribbonCoordinate_eq_affine (upper : Bool) (s : ℂ) (e : ℝ) (i : Fin 3) (l p : ℝ) :
    ribbonCoordinate upper s e i l p = ribbonBaseCoordinate upper s i p +
      (contourWeight l : ℂ) * (ribbonEndCoordinate upper s e i p -
        ribbonBaseCoordinate upper s i p) := by
  unfold ribbonCoordinate ribbonHeight ribbonBaseCoordinate ribbonEndCoordinate
  push_cast
  ring


def ribbonBaseVertex (upper : Bool) (s : ℂ) (j : Fin 4) : ℂ :=
  (ribbonAbscissa s j : ℂ) + I * ((if upper then 0 else -6 * Real.sin (ribbonAngle s j)) : ℝ)
def ribbonEndVertex (upper : Bool) (s : ℂ) (e : ℝ) (j : Fin 4) : ℂ :=
  (ribbonAbscissa s j : ℂ) + I * (ribbonOrdinate s j +
    (if upper then e else -e) * (36 - ribbonAbscissa s j ^ 2) : ℝ)

lemma ribbonBase_endpoints {s : ℂ} (hs : s ∈ note9FullDomain) (upper : Bool) (i : Fin 3) :
    ribbonBaseCoordinate upper s i 0 = ribbonBaseVertex upper s i.castSucc ∧
      ribbonBaseCoordinate upper s i 1 = ribbonBaseVertex upper s i.succ := by
  simp only [ribbonBaseCoordinate, ribbonBaseVertex, (ribbonX_endpoints hs i).1,
    (ribbonX_endpoints hs i).2, ribbonBaseline, ribbonTheta, mul_zero, mul_one, add_zero,
    add_sub_cancel]
  exact ⟨trivial, trivial⟩

lemma ribbonEnd_endpoints {s : ℂ} (hs : s ∈ note9FullDomain) (upper : Bool) (e : ℝ)
    (i : Fin 3) :
    ribbonEndCoordinate upper s e i 0 = ribbonEndVertex upper s e i.castSucc ∧
      ribbonEndCoordinate upper s e i 1 = ribbonEndVertex upper s e i.succ := by
  simp only [ribbonEndCoordinate, ribbonEndVertex, ribbonTarget, ribbonBump,
    (ribbonX_endpoints hs i).1, (ribbonX_endpoints hs i).2,
    (ribbonGraph_endpoints hs i).1, (ribbonGraph_endpoints hs i).2]
  exact ⟨trivial, trivial⟩

lemma ribbon_outer_endpoints (s : ℂ) (upper : Bool) (e : ℝ) :
    ribbonEndVertex upper s e 0 = ribbonBaseVertex upper s 0 ∧
      ribbonEndVertex upper s e 3 = ribbonBaseVertex upper s 3 := by
  cases upper <;> norm_num [ribbonEndVertex, ribbonBaseVertex, ribbonAbscissa,
    ribbonOrdinate, ribbonAngle, Real.arccos_neg_one, Real.arccos_one]

/-- This is the actual three-piece vertical ribbon equality. The root-free
range is supplied above for every deformation parameter and every path point. -/
lemma ribbon_integral_invariant {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) (upper : Bool) :
    (∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1,
      rootCutRoot s (ribbonBaseCoordinate upper s i p) * ribbonBaseP upper s i p) =
    ∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1,
      rootCutRoot s (ribbonEndCoordinate upper s e i p) * ribbonEndP upper s e i p := by
  let B := ribbonBaseCoordinate upper s
  let T := ribbonEndCoordinate upper s e
  let BP := ribbonBaseP upper s
  let TP := ribbonEndP upper s e
  let U : Fin 3 → ℝ → ℝ → ℂ := fun i l p =>
    B i p + (contourWeight l : ℂ) * (T i p - B i p)
  let UP : Fin 3 → ℝ → ℝ → ℂ := fun i l p =>
    BP i p + (contourWeight l : ℂ) * (TP i p - BP i p)
  let UL : Fin 3 → ℝ → ℝ → ℂ := fun i l p =>
    (expandedWeightVelocity l : ℂ) * (T i p - B i p)
  let ULP : Fin 3 → ℝ → ℝ → ℂ := fun i l p =>
    (expandedWeightVelocity l : ℂ) * (TP i p - BP i p)
  have hBc (i : Fin 3) : Continuous (B i) :=
    continuous_iff_continuousAt.mpr fun p => (ribbonBase_hasDerivAt upper s i p).continuousAt
  have hTc (i : Fin 3) : Continuous (T i) :=
    continuous_iff_continuousAt.mpr fun p => (ribbonEnd_hasDerivAt upper s e i p).continuousAt
  have hw : Continuous (fun v : ℝ × ℝ => (contourWeight v.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (contourWeight_differentiable.continuous.comp continuous_fst)
  have hwp : Continuous (fun v : ℝ × ℝ => (expandedWeightVelocity v.1 : ℂ)) := by
    unfold expandedWeightVelocity
    fun_prop
  have hUc (i : Fin 3) : Continuous (fun v : ℝ × ℝ => U i v.1 v.2) :=
    ((hBc i).comp continuous_snd).add (hw.mul
      (((hTc i).comp continuous_snd).sub ((hBc i).comp continuous_snd)))
  have hUPc (i : Fin 3) : Continuous (fun v : ℝ × ℝ => UP i v.1 v.2) :=
    ((ribbonBaseP_continuous upper s i).comp continuous_snd).add (hw.mul
      (((ribbonEndP_continuous upper s e i).comp continuous_snd).sub
        ((ribbonBaseP_continuous upper s i).comp continuous_snd)))
  have hULc (i : Fin 3) : Continuous (fun v : ℝ × ℝ => UL i v.1 v.2) := hwp.mul
    (((hTc i).comp continuous_snd).sub ((hBc i).comp continuous_snd))
  have hULPc (i : Fin 3) : Continuous (fun v : ℝ × ℝ => ULP i v.1 v.2) := hwp.mul
    (((ribbonEndP_continuous upper s e i).comp continuous_snd).sub
      ((ribbonBaseP_continuous upper s i).comp continuous_snd))
  have hUa (i : Fin 3) (l p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      AnalyticAt ℂ (rootCutRoot s) (U i l p) := by
    rw [show U i l p = ribbonCoordinate upper s e i l p from
      (ribbonCoordinate_eq_affine upper s e i l p).symm]
    exact ribbonCoordinate_analytic hs he0 he upper i l hp
  have hL (i : Fin 3) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => U i y p) (UL i l p) l := by
    simpa only [U, UL] using ((expandedWeight_hasDerivAt l).ofReal_comp.mul_const
      (T i p - B i p)).const_add (B i p)
  have hP (i : Fin 3) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (U i l) (UP i l p) p := by
    exact (ribbonBase_hasDerivAt upper s i p).add
      (((ribbonEnd_hasDerivAt upper s e i p).sub
        (ribbonBase_hasDerivAt upper s i p)).const_mul (contourWeight l : ℂ))
  have hLP (i : Fin 3) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => UP i y p) (ULP i l p) l := by
    simpa only [UP, ULP] using ((expandedWeight_hasDerivAt l).ofReal_comp.mul_const
      (TP i p - BP i p)).const_add (BP i p)
  have hPL (i : Fin 3) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (UL i l) (ULP i l p) p :=
    ((ribbonEnd_hasDerivAt upper s e i p).sub
      (ribbonBase_hasDerivAt upper s i p)).const_mul (expandedWeightVelocity l : ℂ)
  have hc (l : ℝ) : ∑ i : Fin 3,
      (rootCutRoot s (U i l 1) * UL i l 1 - rootCutRoot s (U i l 0) * UL i l 0) = 0 := by
    let V (j : Fin 4) : ℂ := rootCutRoot s (ribbonBaseVertex upper s j +
      (contourWeight l : ℂ) * (ribbonEndVertex upper s e j - ribbonBaseVertex upper s j)) *
      ((expandedWeightVelocity l : ℂ) *
        (ribbonEndVertex upper s e j - ribbonBaseVertex upper s j))
    have h0 : V 0 = 0 := by simp only [V, (ribbon_outer_endpoints s upper e).1,
      sub_self, mul_zero]
    have h3 : V 3 = 0 := by simp only [V, (ribbon_outer_endpoints s upper e).2,
      sub_self, mul_zero]
    have hi (i : Fin 3) : rootCutRoot s (U i l 1) * UL i l 1 -
        rootCutRoot s (U i l 0) * UL i l 0 = V i.succ - V i.castSucc := by
      dsimp [U, UL, B, T, V]
      rw [(ribbonBase_endpoints hs upper i).1, (ribbonBase_endpoints hs upper i).2,
        (ribbonEnd_endpoints hs upper e i).1, (ribbonEnd_endpoints hs upper e i).2]
    simp_rw [hi]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero, add_zero]
    change (V 1 - V 0) + ((V 2 - V 1) + (V 3 - V 2)) = 0
    rw [h0, h3]
    ring
  have hh := holomorphic_finite_variation hUc hUPc hULc hULPc hUa hL hP hLP hPL hc 0 1
  simpa only [U, UP, contourWeight_zero, contourWeight_one, ofReal_zero, ofReal_one,
    zero_mul, one_mul, add_zero, add_sub_cancel] using hh


lemma rootCutRoot_real_continuous {s : ℂ} (hs : s ∈ note9FullDomain) :
    Continuous (fun x : ℝ => rootCutRoot s (x : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (rootCutRoot_analytic hs.1 ⟨by norm_num, real_not_rootSegment hs.1 t⟩).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt

lemma ribbon_upper_base_integral {s : ℂ} (hs : s ∈ note9FullDomain) :
    (∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1,
      rootCutRoot s (ribbonBaseCoordinate true s i p) * ribbonBaseP true s i p) =
      ∫ x : ℝ in (-6 : ℝ)..6, rootCutRoot s (x : ℂ) := by
  let P (x : ℝ) := ∫ y : ℝ in (-6 : ℝ)..x, rootCutRoot s (y : ℂ)
  have hi (i : Fin 3) : (∫ p : ℝ in (0 : ℝ)..1,
      rootCutRoot s (ribbonBaseCoordinate true s i p) * ribbonBaseP true s i p) =
      P (ribbonAbscissa s i.succ) - P (ribbonAbscissa s i.castSucc) := by
    have hc : Continuous (ribbonXP s i) := by unfold ribbonXP ribbonTheta; fun_prop
    have hh := complex_compact_integral_reparam _ (rootCutRoot_real_continuous hs)
      (ribbonX s i) (ribbonXP s i) hc.continuousOn
      (fun p _ => ribbonX_hasDerivAt s i p) (-6)
    rw [(ribbonX_endpoints hs i).1, (ribbonX_endpoints hs i).2] at hh
    convert hh using 1
    apply intervalIntegral.integral_congr
    intro p _
    simp [ribbonBaseCoordinate, ribbonBaseP, ribbonBaseline, ribbonBaselineP,
      Complex.real_smul, mul_comm]
  simp_rw [hi]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  change (P (nativeRoot1 s).re - P (-6)) +
    ((P (nativeRoot3 s).re - P (nativeRoot1 s).re) + (P 6 - P (nativeRoot3 s).re)) = P 6
  have h0 : P (-6) = 0 := by simp [P]
  rw [h0]
  ring

lemma ribbonBase_lower_arc (s : ℂ) (i : Fin 3) (p : ℝ) :
    ribbonBaseCoordinate false s i p = expandedArc 1 (ribbonTheta s i p / Real.pi) := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : -((Real.pi : ℂ) * I) * ((ribbonTheta s i p / Real.pi : ℝ) : ℂ) =
      -(ribbonTheta s i p : ℂ) * I := by
    push_cast
    field_simp [hp]
  rw [terminal_arc_formula]
  unfold lowerArcPhase
  rw [he]
  apply Complex.ext <;>
    simp [ribbonBaseCoordinate, ribbonBaseline, ribbonX, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma ribbonBase_lower_velocity (s : ℂ) (i : Fin 3) (p : ℝ) :
    ribbonBaseP false s i p =
      (ribbonThetaP s i / Real.pi : ℝ) •
        expandedPieceP true 1 (ribbonTheta s i p / Real.pi) := by
  have hb := ((expanded_coordinate_jets true 1 (ribbonTheta s i p / Real.pi)).2.1).scomp p
    ((ribbonTheta_hasDerivAt s i p).div_const Real.pi)
  have hb' : HasDerivAt (ribbonBaseCoordinate false s i)
      ((ribbonThetaP s i / Real.pi : ℝ) •
        expandedPieceP true 1 (ribbonTheta s i p / Real.pi)) p := by
    convert hb using 1
    funext t
    exact ribbonBase_lower_arc s i t
  exact (ribbonBase_hasDerivAt false s i p).unique hb'

lemma ribbon_lower_base_integral {s : ℂ} (hs : s ∈ note9FullDomain) :
    (∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1,
      rootCutRoot s (ribbonBaseCoordinate false s i p) * ribbonBaseP false s i p) =
      -(∫ p : ℝ in (0 : ℝ)..1, expandedArcRoot s 1 p * expandedPieceP true 1 p) := by
  let F : ℝ → ℂ := fun p => expandedArcRoot s 1 p * expandedPieceP true 1 p
  let P (x : ℝ) := ∫ y : ℝ in (0 : ℝ)..x, F y
  have hc : Continuous F := by
    have hR : Continuous (expandedArcRoot s 1) := continuous_iff_continuousAt.mpr
      fun p => (terminal_root_time_differentiable hs p).continuousAt
    apply hR.mul
    change Continuous (fun p : ℝ => (expandedRadius 1 : ℂ) *
      (-((Real.pi : ℂ) * I)) * lowerArcPhase (p : ℂ))
    unfold lowerArcPhase
    fun_prop
  have hi (i : Fin 3) : (∫ p : ℝ in (0 : ℝ)..1,
      rootCutRoot s (ribbonBaseCoordinate false s i p) * ribbonBaseP false s i p) =
      P (ribbonAngle s i.succ / Real.pi) - P (ribbonAngle s i.castSucc / Real.pi) := by
    have hh := complex_compact_integral_reparam F hc
      (fun p => ribbonTheta s i p / Real.pi) (fun _ => ribbonThetaP s i / Real.pi)
      continuousOn_const (fun p _ => (ribbonTheta_hasDerivAt s i p).div_const Real.pi) 0
    simp only [ribbonTheta, mul_zero, mul_one, add_zero, add_sub_cancel] at hh
    convert hh using 1
    apply intervalIntegral.integral_congr
    intro p hp
    have hp' : p ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp
    have ht : ribbonTheta s i p / Real.pi ∈ Icc (0 : ℝ) 1 := by
      have hh := ribbonTheta_mem hs i hp'
      exact ⟨div_nonneg hh.1 Real.pi_pos.le, (div_le_one Real.pi_pos).mpr hh.2⟩
    change rootCutRoot s (ribbonBaseCoordinate false s i p) * ribbonBaseP false s i p =
      (ribbonThetaP s i / Real.pi : ℝ) • F (ribbonTheta s i p / Real.pi)
    rw [ribbonBase_lower_arc, ribbonBase_lower_velocity]
    have hroot : rootCutRoot s (expandedArc 1 (ribbonTheta s i p / Real.pi)) =
        expandedArcRoot s 1 (ribbonTheta s i p / Real.pi) := rootCutRoot_on_terminal hs ht
    rw [hroot]
    dsimp [F]
    ring
  simp_rw [hi]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  have h0 : P (ribbonAngle s 3 / Real.pi) = 0 := by
    norm_num [ribbonAngle, ribbonAbscissa, P]
  have h3 : P (ribbonAngle s 0 / Real.pi) = P 1 := by
    norm_num [ribbonAngle, ribbonAbscissa, Real.pi_ne_zero]
  change (P (ribbonAngle s 1 / Real.pi) - P (ribbonAngle s 0 / Real.pi)) +
    ((P (ribbonAngle s 2 / Real.pi) - P (ribbonAngle s 1 / Real.pi)) +
      (P (ribbonAngle s 3 / Real.pi) - P (ribbonAngle s 2 / Real.pi))) = -P 1
  rw [h0, h3]
  ring

lemma originalJ_eq_two_ribbon_banks {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) :
    positiveNote9Period s =
      (∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1,
        rootCutRoot s (ribbonEndCoordinate true s e i p) * ribbonEndP true s e i p) -
      ∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1,
        rootCutRoot s (ribbonEndCoordinate false s e i p) * ribbonEndP false s e i p := by
  rw [← ribbon_integral_invariant hs he0 he true,
    ← ribbon_integral_invariant hs he0 he false, ribbon_upper_base_integral hs,
    ribbon_lower_base_integral hs, sub_neg_eq_add]
  apply (originalJ_eq_cutOuter hs).trans
  congr 1
  apply intervalIntegral.integral_congr
  intro p hp
  have hp' : p ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp
  change rootCutRoot s (expandedArc 1 p) * expandedPieceP true 1 p = _
  have hroot : rootCutRoot s (expandedArc 1 p) = expandedArcRoot s 1 p :=
    rootCutRoot_on_terminal hs hp'
  rw [hroot]


/-- The lower-bank continuous radical is deliberately different from the
principal value on the negative real axis. -/
def lowerBankSqrt (z : ℂ) : ℂ :=
  ((Real.sqrt ((‖z‖ + z.re) / 2) : ℝ) : ℂ) -
    ((Real.sqrt ((‖z‖ - z.re) / 2) : ℝ) : ℂ) * I

lemma lowerBankSqrt_continuous : Continuous lowerBankSqrt := by
  unfold lowerBankSqrt
  fun_prop

lemma sqrt_eq_lowerBank {z : ℂ} (hz : z.im < 0) : sqrt z = lowerBankSqrt z := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [not_le.mpr hz, lowerBankSqrt, sub_eq_add_neg]

lemma lowerBankSqrt_negative {r : ℝ} (hr : 0 ≤ r) :
    lowerBankSqrt (-(r : ℂ)) = -(Real.sqrt r : ℂ) * I := by
  simp [lowerBankSqrt, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma upperBankSqrt_negative {r : ℝ} (hr : 0 ≤ r) :
    lowerUpperSqrtFormula (-(r : ℂ)) = (Real.sqrt r : ℂ) * I := by
  simp [lowerUpperSqrtFormula, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma rootSegmentPoint_sub_r3 (s : ℂ) (t : ℝ) :
    rootSegmentPoint s t - nativeRoot3 s = -segmentScale s * (t : ℂ) := by
  unfold rootSegmentPoint
  ring

lemma rootSegment_ratio {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : 0 < t) :
    rootCutRatio s (rootSegmentPoint s t) = -((1 - t) / t : ℝ) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold rootCutRatio rootSegmentPoint
  have ha := segmentScale_ne_zero hs
  have he : nativeRoot3 s - nativeRoot1 s = segmentScale s := rfl
  push_cast
  field_simp [ha, ht']
  dsimp [segmentScale]
  ring

lemma rootSegment_ratio_shift_im (s : ℂ) (t d : ℝ) :
    (rootCutRatio s (rootSegmentPoint s t + I * (d : ℂ))).im =
      -(segmentScale s).re * d /
        normSq (rootSegmentPoint s t + I * (d : ℂ) - nativeRoot3 s) := by
  rw [rootCutRatio, Complex.div_im, ← sub_div]
  congr 1
  simp only [rootSegmentPoint, segmentScale, sub_re, sub_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, add_re, add_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add]
  ring

lemma rootSegment_shift_den_ne {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : 0 < t) (d : ℝ) :
    rootSegmentPoint s t + I * (d : ℂ) - nativeRoot3 s ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [rootSegmentPoint, segmentScale, sub_re, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, add_re, mul_zero, zero_mul, sub_zero, zero_re, add_zero] at hr
  have ha := segmentScale_re hs
  change 2 < (nativeRoot3 s).re - (nativeRoot1 s).re at ha
  nlinarith

lemma segmentWeight_ratio_sqrt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t * Real.sqrt ((1 - t) / t) = segmentWeight t := by
  have hr : 0 ≤ (1 - t) / t := div_nonneg (by linarith [ht.2]) ht.1.le
  have hh := Real.sq_sqrt hr
  have hq := segmentWeight_square ⟨ht.1.le, ht.2.le⟩
  have he : t * ((1 - t) / t) = 1 - t := by field_simp [ht.1.ne']
  have hsq : (t * Real.sqrt ((1 - t) / t)) ^ 2 = t * (1 - t) := by
    rw [mul_pow, hh]
    calc
      t ^ 2 * ((1 - t) / t) = t * (t * ((1 - t) / t)) := by ring
      _ = t * (1 - t) := by rw [he]
  have hn := mul_nonneg ht.1.le (Real.sqrt_nonneg ((1 - t) / t))
  nlinarith [segmentWeight_nonneg t]


def segmentBankSqrt (upper : Bool) (z : ℂ) : ℂ :=
  if upper then lowerBankSqrt z else lowerUpperSqrtFormula z

def segmentBankShift (upper : Bool) (s : ℂ) (t d : ℝ) : ℂ :=
  rootSegmentPoint s t + I * ((if upper then d else -d : ℝ) : ℂ)

def segmentBankRoot (upper : Bool) (s : ℂ) (t d : ℝ) : ℂ :=
  -(segmentBankShift upper s t d - nativeRoot3 s) *
    segmentBankSqrt upper (rootCutRatio s (segmentBankShift upper s t d)) *
      sqrt (segmentBankShift upper s t d - nativeRoot2 s) / ((Real.sqrt 3 : ℝ) : ℂ)

lemma segmentBankSqrt_continuous (upper : Bool) : Continuous (segmentBankSqrt upper) := by
  cases upper
  · exact lowerUpperSqrtFormula_continuous
  · exact lowerBankSqrt_continuous

lemma segmentBankShift_continuous (upper : Bool) (s : ℂ) (t : ℝ) :
    Continuous (segmentBankShift upper s t) := by
  change Continuous (fun d => rootSegmentPoint s t + I *
    ((if upper then d else -d : ℝ) : ℂ))
  split_ifs <;> fun_prop

lemma segmentBankShift_zero (upper : Bool) (s : ℂ) (t : ℝ) :
    segmentBankShift upper s t 0 = rootSegmentPoint s t := by
  cases upper <;> simp [segmentBankShift]

lemma segmentBankRoot_eq {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {d : ℝ} (hd : 0 < d) (upper : Bool) :
    segmentBankRoot upper s t d = rootCutRoot s (segmentBankShift upper s t d) := by
  have ha : 0 < (segmentScale s).re := lt_trans (by norm_num) (segmentScale_re hs)
  have hsq (q : ℝ) : 0 < normSq (rootSegmentPoint s t + I * (q : ℂ) - nativeRoot3 s) :=
    normSq_pos.mpr (rootSegment_shift_den_ne hs ht.1 q)
  have he : sqrt (rootCutRatio s (segmentBankShift upper s t d)) =
      segmentBankSqrt upper (rootCutRatio s (segmentBankShift upper s t d)) := by
    cases upper
    · apply lowerSqrt_eq_upperFormula
      change 0 ≤ (rootCutRatio s (rootSegmentPoint s t + I * ((-d : ℝ) : ℂ))).im
      rw [rootSegment_ratio_shift_im]
      exact (div_pos (by nlinarith [mul_pos ha hd]) (hsq (-d))).le
    · apply sqrt_eq_lowerBank
      change (rootCutRatio s (rootSegmentPoint s t + I * (d : ℂ))).im < 0
      rw [rootSegment_ratio_shift_im]
      exact div_neg_of_neg_of_pos (by nlinarith [mul_pos ha hd]) (hsq d)
  unfold segmentBankRoot rootCutRoot
  rw [he]

lemma segmentBankRoot_continuousAt_zero {s : ℂ} (hs : 0 < s.im)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (upper : Bool) :
    ContinuousAt (segmentBankRoot upper s t) 0 := by
  have hU := (segmentBankShift_continuous upper s t).continuousAt (x := 0)
  have h3 : segmentBankShift upper s t 0 - nativeRoot3 s ≠ 0 := by
    rw [segmentBankShift_zero]
    have hh := rootSegment_shift_den_ne hs ht.1 0
    simpa using hh
  have hQ : ContinuousAt (fun d => rootCutRatio s (segmentBankShift upper s t d)) 0 :=
    (hU.sub_const _).div (hU.sub_const _) h3
  have h2 : (segmentBankShift upper s t 0 - nativeRoot2 s).im ≠ 0 := by
    rw [segmentBankShift_zero, sub_im]
    have hl := nativeRoots_locations hs
    linarith [rootSegmentPoint_im_neg hs ⟨ht.1.le, ht.2.le⟩, hl.2.2.1]
  have hS := (Complex.differentiableAt_sqrt (Or.inr h2)).continuousAt.comp
    (f := fun d => segmentBankShift upper s t d - nativeRoot2 s) (hU.sub_const _)
  exact (((hU.sub_const _).neg.mul
    ((segmentBankSqrt_continuous upper).continuousAt.comp hQ)).mul hS).div_const _

lemma segmentBankRoot_zero {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (upper : Bool) :
    segmentBankRoot upper s t 0 = if upper then rootSegmentRoot s t else -rootSegmentRoot s t := by
  have hr : 0 ≤ (1 - t) / t := div_nonneg (by linarith [ht.2]) ht.1.le
  have hweight : (t : ℂ) * (Real.sqrt ((1 - t) / t) : ℂ) = (segmentWeight t : ℂ) := by
    rw [← ofReal_mul, segmentWeight_ratio_sqrt ht]
  unfold segmentBankRoot
  rw [segmentBankShift_zero, rootSegmentPoint_sub_r3, rootSegment_ratio hs ht.1,
    segment_last_sqrt_product hs ⟨ht.1.le, ht.2.le⟩]
  cases upper
  · change -(-segmentScale s * (t : ℂ)) *
        lowerUpperSqrtFormula (-((1 - t) / t : ℝ) : ℂ) *
        (sqrt (segmentScale s) * sqrt (segmentZeta s - (t : ℂ))) /
          ((Real.sqrt 3 : ℝ) : ℂ) = -rootSegmentRoot s t
    rw [upperBankSqrt_negative hr]
    calc
      _ = -(-I / ((Real.sqrt 3 : ℝ) : ℂ) * segmentScale s * sqrt (segmentScale s) *
          ((t : ℂ) * (Real.sqrt ((1 - t) / t) : ℂ)) *
          sqrt (segmentZeta s - (t : ℂ))) := by ring
      _ = _ := by rw [hweight]; rfl
  · change -(-segmentScale s * (t : ℂ)) *
        lowerBankSqrt (-((1 - t) / t : ℝ) : ℂ) *
        (sqrt (segmentScale s) * sqrt (segmentZeta s - (t : ℂ))) /
          ((Real.sqrt 3 : ℝ) : ℂ) = rootSegmentRoot s t
    rw [lowerBankSqrt_negative hr]
    calc
      _ = (-I / ((Real.sqrt 3 : ℝ) : ℂ) * segmentScale s * sqrt (segmentScale s) *
          ((t : ℂ) * (Real.sqrt ((1 - t) / t) : ℂ)) *
          sqrt (segmentZeta s - (t : ℂ))) := by ring
      _ = _ := by rw [hweight]; rfl

lemma rootCutRoot_bank_tendsto {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (upper : Bool) :
    Tendsto (fun d => rootCutRoot s (segmentBankShift upper s t d))
      (𝓝[>] (0 : ℝ)) (𝓝 (if upper then rootSegmentRoot s t else -rootSegmentRoot s t)) := by
  have hh : Tendsto (segmentBankRoot upper s t) (𝓝[>] (0 : ℝ))
      (𝓝 (segmentBankRoot upper s t 0)) :=
    (segmentBankRoot_continuousAt_zero hs ht upper).tendsto.mono_left nhdsWithin_le_nhds
  rw [segmentBankRoot_zero hs ht upper] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact segmentBankRoot_eq hs ht hd upper


lemma ribbonLambda_strict {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ribbonLambda s i p ∈ Ioo (0 : ℝ) 1 := by
  have ha := ribbonAngle_step hs i
  have ht : ribbonAngle s i.succ < ribbonTheta s i p ∧
      ribbonTheta s i p < ribbonAngle s i.castSucc := by
    dsimp [ribbonTheta]
    constructor <;> nlinarith [hp.1, hp.2]
  have hm := ribbonTheta_mem hs i ⟨hp.1.le, hp.2.le⟩
  have h1 := Real.strictAntiOn_cos hm
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ht.2
  have h2 := Real.strictAntiOn_cos
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hm ht.1
  change Real.cos (ribbonAngle s i.castSucc) < Real.cos (ribbonTheta s i p) at h1
  change Real.cos (ribbonTheta s i p) < Real.cos (ribbonAngle s i.succ) at h2
  have hx1 := ribbonAngle_cos hs i.castSucc
  have hx2 := ribbonAngle_cos hs i.succ
  have hx : ribbonAbscissa s i.castSucc < ribbonX s i p ∧
      ribbonX s i p < ribbonAbscissa s i.succ := by
    dsimp [ribbonX]
    constructor <;> linarith
  unfold ribbonLambda
  have hd := sub_pos.mpr (ribbonAbscissa_step hs i)
  exact ⟨div_pos (sub_pos.mpr hx.1) hd, (div_lt_one hd).mpr (by linarith [hx.2])⟩

lemma ribbon_middle_is_bank {s : ℂ} (hs : s ∈ note9FullDomain) (upper : Bool) (e p : ℝ) :
    ribbonEndCoordinate upper s e 1 p =
      segmentBankShift upper s (1 - ribbonLambda s 1 p) (e * ribbonBump s 1 p) := by
  have hx := ribbonX_affine hs 1 p
  change ribbonX s 1 p = (nativeRoot1 s).re +
    ((nativeRoot3 s).re - (nativeRoot1 s).re) * ribbonLambda s 1 p at hx
  cases upper <;> apply Complex.ext <;>
    simp [ribbonEndCoordinate, ribbonTarget, ribbonGraph, ribbonOrdinate, segmentBankShift,
      rootSegmentPoint, segmentScale,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [hx]

lemma ribbonEndP_parameter_continuous (upper : Bool) (s : ℂ) (i : Fin 3) :
    Continuous (fun v : ℝ × ℝ => ribbonEndP upper s v.1 i v.2) := by
  change Continuous (fun v : ℝ × ℝ => (ribbonXP s i v.2 : ℂ) +
    I * (ribbonTargetP upper s v.1 i v.2 : ℂ))
  unfold ribbonTargetP ribbonGraphP ribbonX ribbonXP ribbonTheta
  split_ifs <;> fun_prop

lemma ribbonEnd_parameter_continuous (upper : Bool) (s : ℂ) (i : Fin 3) :
    Continuous (fun v : ℝ × ℝ => ribbonEndCoordinate upper s v.1 i v.2) := by
  change Continuous (fun v : ℝ × ℝ => (ribbonX s i v.2 : ℂ) +
    I * (ribbonTarget upper s v.1 i v.2 : ℂ))
  unfold ribbonTarget ribbonGraph ribbonLambda ribbonBump ribbonX ribbonTheta
  split_ifs <;> fun_prop

lemma ribbon_middle_bump_pos {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 < ribbonBump s 1 p := by
  have hr := ribbonX_range hs 1 hp
  change (nativeRoot1 s).re ≤ ribbonX s 1 p ∧ ribbonX s 1 p ≤ (nativeRoot3 s).re at hr
  have hn := original_roots_norm hs
  have h1 := (abs_le.mp (abs_re_le_norm (nativeRoot1 s))).1
  have h3 := (abs_le.mp (abs_re_le_norm (nativeRoot3 s))).2
  have hx : -4 < ribbonX s 1 p ∧ ribbonX s 1 p < 4 := by
    constructor <;> linarith
  dsimp [ribbonBump]
  nlinarith [sq_nonneg (ribbonX s 1 p + 4), sq_nonneg (ribbonX s 1 p - 4)]

lemma ribbon_middle_root_tendsto {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (upper : Bool) :
    Tendsto (fun e => rootCutRoot s (ribbonEndCoordinate upper s e 1 p))
      (𝓝[>] (0 : ℝ)) (𝓝 (if upper then rootSegmentRoot s (1 - ribbonLambda s 1 p)
        else -rootSegmentRoot s (1 - ribbonLambda s 1 p))) := by
  have ht := ribbonLambda_strict hs 1 hp
  have hb := ribbon_middle_bump_pos hs p ⟨hp.1.le, hp.2.le⟩
  have he : Tendsto (fun e : ℝ => e * ribbonBump s 1 p) (𝓝[>] (0 : ℝ))
      (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuousAt_id (x := (0 : ℝ))).mul_const
        (ribbonBump s 1 p)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact mul_pos he hb
  have hh := (rootCutRoot_bank_tendsto hs.1
    (show 1 - ribbonLambda s 1 p ∈ Ioo (0 : ℝ) 1 by
      constructor <;> linarith [ht.1, ht.2]) upper).comp he
  apply hh.congr'
  filter_upwards with e
  rw [ribbon_middle_is_bank hs]
  rfl


lemma ribbonGraph_abs_le_four {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : |ribbonGraph s i p| ≤ 4 := by
  have hr := original_roots_norm hs
  have h1 := (abs_le.mp (abs_im_le_norm (nativeRoot1 s))).1
  have h3 := (abs_le.mp (abs_im_le_norm (nativeRoot3 s))).1
  have hy (j : Fin 4) : -4 ≤ ribbonOrdinate s j := by
    fin_cases j <;> norm_num [ribbonOrdinate] <;> linarith
  have ht := ribbonLambda_mem hs i hp
  have ha := mul_nonneg (show 0 ≤ 1 - ribbonLambda s i p by linarith [ht.2])
    (show 0 ≤ ribbonOrdinate s i.castSucc + 4 by linarith [hy i.castSucc])
  have hb := mul_nonneg ht.1
    (show 0 ≤ ribbonOrdinate s i.succ + 4 by linarith [hy i.succ])
  apply abs_le.mpr
  constructor
  · dsimp [ribbonGraph]
    nlinarith
  · exact le_trans (ribbonGraph_nonpos hs i hp) (by norm_num)

lemma ribbonEnd_norm_le_eleven {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ‖ribbonEndCoordinate upper s e i p‖ ≤ 11 := by
  have hx := ribbonX_range hs i hp
  have hx' : |ribbonX s i p| ≤ 6 := abs_le.mpr
    ⟨le_trans (ribbonAbscissa_bounds hs i.castSucc).1 hx.1,
      le_trans hx.2 (ribbonAbscissa_bounds hs i.succ).2⟩
  have hg := ribbonGraph_abs_le_four hs i hp
  have hb := ribbonBump_bounds s i p
  have he' := (ribbonEpsilon_bounds he).1
  have hB : |e * ribbonBump s i p| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg he0 hb.1)]
    have hm := mul_le_mul_of_nonneg_left hb.2 he0
    linarith
  have ht : |ribbonTarget upper s e i p| ≤ 5 := by
    cases upper
    · have hh := abs_add_le (ribbonGraph s i p) (-e * ribbonBump s i p)
      simp only [neg_mul, abs_neg] at hh
      change |ribbonGraph s i p + -e * ribbonBump s i p| ≤ 5
      rw [neg_mul]
      exact hh.trans (show |ribbonGraph s i p| + |e * ribbonBump s i p| ≤ 5 by linarith)
    · have hh := abs_add_le (ribbonGraph s i p) (e * ribbonBump s i p)
      exact hh.trans (by linarith)
  have hh := norm_add_le (ribbonX s i p : ℂ) (I * (ribbonTarget upper s e i p : ℂ))
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh.trans (by linarith)

lemma ribbonEnd_root_norm_le {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ‖rootCutRoot s (ribbonEndCoordinate upper s e i p)‖ ≤ 1000 := by
  let u := ribbonEndCoordinate upper s e i p
  have hu := ribbonEnd_norm_le_eleven hs he0.le he upper i hp
  have hsq : ‖rootCutRoot s u‖ ^ 2 = ‖nativeCubic u s‖ := by
    have hcut : u ∉ rootSegmentSet s := by
      have hh := ribbonCoordinate_off_segment hs he0 upper i 1 hp
      simpa [ribbonCoordinate_eq_affine, contourWeight_one] using hh
    simpa only [norm_pow] using congrArg norm
      (rootCutRoot_square hs.1 (rootCut_ne_r3 hcut))
  have hP : ‖nativeCubic u s‖ ≤ ‖u‖ ^ 3 / 3 + ‖u‖ ^ 2 + ‖s‖ := by
    have h1 := norm_add_le (u ^ 3 / 3 + u ^ 2) s
    have h2 := norm_add_le (u ^ 3 / 3) (u ^ 2)
    have hh : ‖u ^ 3 / 3 + u ^ 2 + s‖ ≤ ‖u ^ 3 / 3‖ + ‖u ^ 2‖ + ‖s‖ := by
      linarith
    simpa only [nativeCubic, norm_div, norm_pow, Complex.norm_ofNat] using hh
  have h2 : ‖u‖ ^ 2 ≤ 121 := by nlinarith [norm_nonneg u]
  have h3 : ‖u‖ ^ 3 ≤ 1331 := by
    have hh := pow_le_pow_left₀ (norm_nonneg u) hu 3
    norm_num at hh
    exact hh
  nlinarith [hs.2, norm_nonneg (rootCutRoot s u)]

lemma ribbonEnd_zero_eq (s : ℂ) (i : Fin 3) (p : ℝ) :
    ribbonEndCoordinate true s 0 i p = ribbonEndCoordinate false s 0 i p := by
  simp [ribbonEndCoordinate, ribbonTarget]

lemma ribbonEndP_zero_eq (s : ℂ) (i : Fin 3) (p : ℝ) :
    ribbonEndP true s 0 i p = ribbonEndP false s 0 i p := by
  simp [ribbonEndP, ribbonTargetP]

lemma rootSegmentPoint_re_bounds {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (nativeRoot1 s).re ≤ (rootSegmentPoint s t).re ∧
      (rootSegmentPoint s t).re ≤ (nativeRoot3 s).re := by
  have ha := segmentScale_re hs
  change 2 < (nativeRoot3 s).re - (nativeRoot1 s).re at ha
  rw [rootSegmentPoint_re]
  constructor <;> nlinarith [ht.1, ht.2]

lemma ribbon_side_zero_analytic {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    (hi : i ≠ 1) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (rootCutRoot s) (ribbonEndCoordinate true s 0 i p) := by
  have ht := ribbonLambda_strict hs i hp
  have hx := ribbonX_affine hs i p
  have hd := sub_pos.mpr (ribbonAbscissa_step hs i)
  have hy : (ribbonEndCoordinate true s 0 i p).im ≤ 0 := by
    simp only [ribbonEndCoordinate, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, zero_add, ribbonTarget, ite_true, zero_mul, add_zero]
    exact ribbonGraph_nonpos hs i ⟨hp.1.le, hp.2.le⟩
  apply rootCutRoot_analytic hs.1 ⟨hy, ?_⟩
  rintro ⟨t, ht', heq⟩
  have hre : ribbonX s i p = (rootSegmentPoint s t).re := by
    have hh := congrArg Complex.re heq
    simpa only [ribbonEndCoordinate, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_self, add_zero] using hh.symm
  have hr := rootSegmentPoint_re_bounds hs.1 ht'
  have h1 := mul_pos (sub_pos.mpr ht.2) hd
  have h2 := mul_pos ht.1 hd
  fin_cases i
  · change ribbonX s 0 p = -6 + ((nativeRoot1 s).re - -6) * ribbonLambda s 0 p at hx
    change ribbonX s 0 p = (rootSegmentPoint s t).re at hre
    change 0 < (1 - ribbonLambda s 0 p) * ((nativeRoot1 s).re - -6) at h1
    nlinarith [hr.1]
  · exact (hi rfl).elim
  · change ribbonX s 2 p = (nativeRoot3 s).re +
      (6 - (nativeRoot3 s).re) * ribbonLambda s 2 p at hx
    change ribbonX s 2 p = (rootSegmentPoint s t).re at hre
    change 0 < ribbonLambda s 2 p * (6 - (nativeRoot3 s).re) at h2
    nlinarith [hr.2]

def ribbonDifference (s : ℂ) (i : Fin 3) (e p : ℝ) : ℂ :=
  rootCutRoot s (ribbonEndCoordinate true s e i p) * ribbonEndP true s e i p -
    rootCutRoot s (ribbonEndCoordinate false s e i p) * ribbonEndP false s e i p

def ribbonDifferenceLimit (s : ℂ) (i : Fin 3) (p : ℝ) : ℂ :=
  if i = 1 then 2 * rootSegmentRoot s (1 - ribbonLambda s 1 p) * ribbonEndP true s 0 1 p
  else 0

lemma ribbonDifference_pointwise {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun e => ribbonDifference s i e p) (𝓝[>] (0 : ℝ))
      (𝓝 (ribbonDifferenceLimit s i p)) := by
  have hTP (upper : Bool) : Tendsto (fun e => ribbonEndP upper s e i p)
      (𝓝[>] (0 : ℝ)) (𝓝 (ribbonEndP upper s 0 i p)) := by
    have hf : ContinuousAt (fun e => ribbonEndP upper s e i p) 0 :=
      (ribbonEndP_parameter_continuous upper s i).continuousAt.comp
      (f := fun e : ℝ => (e, p)) (continuous_id.prodMk continuous_const).continuousAt
    exact hf.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hi : i = 1
  · subst i
    have hu := (ribbon_middle_root_tendsto hs hp true).mul (hTP true)
    have hl := (ribbon_middle_root_tendsto hs hp false).mul (hTP false)
    have hh := hu.sub hl
    rw [← ribbonEndP_zero_eq] at hh
    convert hh using 1
    · rfl
    · dsimp [ribbonDifferenceLimit]
      ring
  · have hR : ContinuousAt (rootCutRoot s) (ribbonEndCoordinate true s 0 i p) :=
      (ribbon_side_zero_analytic hs i hi hp).continuousAt
    have hE (upper : Bool) : Tendsto (fun e => rootCutRoot s
        (ribbonEndCoordinate upper s e i p)) (𝓝[>] (0 : ℝ))
        (𝓝 (rootCutRoot s (ribbonEndCoordinate upper s 0 i p))) := by
      have hh : ContinuousAt (rootCutRoot s) (ribbonEndCoordinate upper s 0 i p) := by
        cases upper
        · rwa [← ribbonEnd_zero_eq]
        · exact hR
      exact (hh.comp (f := fun e => ribbonEndCoordinate upper s e i p)
        ((ribbonEnd_parameter_continuous upper s i).continuousAt.comp
          (f := fun e : ℝ => (e, p))
          (continuous_id.prodMk continuous_const).continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
    have hh := ((hE true).mul (hTP true)).sub ((hE false).mul (hTP false))
    rw [← ribbonEnd_zero_eq, ← ribbonEndP_zero_eq, sub_self] at hh
    change Tendsto (fun e => rootCutRoot s (ribbonEndCoordinate true s e i p) *
      ribbonEndP true s e i p - rootCutRoot s (ribbonEndCoordinate false s e i p) *
      ribbonEndP false s e i p) _ _
    simpa only [ribbonDifferenceLimit, hi, ite_false] using hh


lemma ribbonEnd_analytic {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (rootCutRoot s) (ribbonEndCoordinate upper s e i p) := by
  have hh := ribbonCoordinate_analytic hs he0 he upper i 1 hp
  simpa only [ribbonCoordinate_eq_affine, contourWeight_one, ofReal_one,
    one_mul, add_sub_cancel] using hh

lemma ribbonEndForm_integrable {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) (upper : Bool) (i : Fin 3) :
    IntervalIntegrable (fun p => rootCutRoot s (ribbonEndCoordinate upper s e i p) *
      ribbonEndP upper s e i p) volume 0 1 := by
  have hR : ContinuousOn (fun p => rootCutRoot s (ribbonEndCoordinate upper s e i p))
      (Icc (0 : ℝ) 1) := fun p hp =>
    ((ribbonEnd_analytic hs he0 he upper i hp).continuousAt.comp
      (ribbonEnd_hasDerivAt upper s e i p).continuousAt).continuousWithinAt
  exact (hR.mul (ribbonEndP_continuous upper s e i).continuousOn).intervalIntegrable_of_Icc
    (by norm_num)

lemma ribbonDifference_integrable {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) (i : Fin 3) :
    IntervalIntegrable (ribbonDifference s i e) volume 0 1 :=
  (ribbonEndForm_integrable hs he0 he true i).sub
    (ribbonEndForm_integrable hs he0 he false i)

lemma originalJ_eq_ribbonDifference {s : ℂ} (hs : s ∈ note9FullDomain) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ ribbonEpsilon s) :
    positiveNote9Period s = ∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1, ribbonDifference s i e p := by
  rw [originalJ_eq_two_ribbon_banks hs he0 he]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (intervalIntegral.integral_sub (ribbonEndForm_integrable hs he0 he true i)
    (ribbonEndForm_integrable hs he0 he false i)).symm

lemma ribbonDifference_dominated {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ∃ C : ℝ, ∀ e : ℝ, 0 < e → e ≤ ribbonEpsilon s →
      ∀ p ∈ Icc (0 : ℝ) 1, ‖ribbonDifference s i e p‖ ≤ C := by
  obtain ⟨A, hA⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      (ribbonEndP_parameter_continuous true s i).continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      (ribbonEndP_parameter_continuous false s i).continuousOn
  refine ⟨1000 * (max A 0 + max B 0), ?_⟩
  intro e he0 he p hp
  have he' : e ∈ Icc (0 : ℝ) 1 :=
    ⟨he0.le, le_trans (ribbonEpsilon_bounds he).1 (by norm_num)⟩
  have hAp : ‖ribbonEndP true s e i p‖ ≤ max A 0 := (hA (e, p) ⟨he', hp⟩).trans
    (le_max_left _ _)
  have hBp : ‖ribbonEndP false s e i p‖ ≤ max B 0 := (hB (e, p) ⟨he', hp⟩).trans
    (le_max_left _ _)
  have ht := mul_le_mul (ribbonEnd_root_norm_le hs he0 he true i hp) hAp
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1000)
  have hb := mul_le_mul (ribbonEnd_root_norm_le hs he0 he false i hp) hBp
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1000)
  have hh := norm_sub_le (rootCutRoot s (ribbonEndCoordinate true s e i p) *
    ribbonEndP true s e i p) (rootCutRoot s (ribbonEndCoordinate false s e i p) *
      ribbonEndP false s e i p)
  rw [norm_mul, norm_mul] at hh
  exact hh.trans (by linarith)

/-- Dominated convergence includes the genuine caps: the only excluded times
are the finitely many bank endpoints, where no ordinary root is asserted. -/
lemma ribbonDifference_integral_tendsto {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    Tendsto (fun e => ∫ p : ℝ in (0 : ℝ)..1, ribbonDifference s i e p)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s i p)) := by
  obtain ⟨C, hC⟩ := ribbonDifference_dominated hs i
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e ∧ e ≤ ribbonEpsilon s := by
    have hh : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), e < ribbonEpsilon s :=
      eventually_lt_nhds (ribbonEpsilon_pos hs.1)
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with e he he'
    exact ⟨he, he'.le⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
  · filter_upwards [hevent] with e he
    exact (ribbonDifference_integrable hs he.1 he.2 i).def'.aestronglyMeasurable
  · filter_upwards [hevent] with e he
    exact Filter.Eventually.of_forall fun p hp => hC e he.1 he.2 p (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc hp)
  · exact intervalIntegrable_const
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with p hp1
    intro hp
    have hp' : p ∈ Ioo (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hp
      exact ⟨hp.1, lt_of_le_of_ne hp.2 hp1⟩
    exact ribbonDifference_pointwise hs i hp'


/-- In particular, each genuine cap has a uniform O(length) bound. -/
lemma ribbonDifference_cap_bound {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ∃ C : ℝ, ∀ e : ℝ, 0 < e → e ≤ ribbonEpsilon s →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        ‖∫ p : ℝ in a..b, ribbonDifference s i e p‖ ≤ C * (b - a) := by
  obtain ⟨C, hC⟩ := ribbonDifference_dominated hs i
  refine ⟨C, ?_⟩
  intro e he0 he a b ha hab hb
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := ribbonDifference s i e) (C := C) (fun p hp => hC e he0 he p (by
      rw [uIoc_of_le hab] at hp
      exact ⟨le_trans ha hp.1.le, le_trans hp.2 hb⟩))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh

def ribbonLambdaP (s : ℂ) (i : Fin 3) (p : ℝ) : ℝ :=
  ribbonXP s i p / (ribbonAbscissa s i.succ - ribbonAbscissa s i.castSucc)

lemma ribbonLambda_hasDerivAt (s : ℂ) (i : Fin 3) (p : ℝ) :
    HasDerivAt (ribbonLambda s i) (ribbonLambdaP s i p) p :=
  ((ribbonX_hasDerivAt s i p).sub_const _).div_const _

lemma ribbonLambda_endpoints {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ribbonLambda s i 0 = 0 ∧ ribbonLambda s i 1 = 1 := by
  have hn := (sub_pos.mpr (ribbonAbscissa_step hs i)).ne'
  simp [ribbonLambda, (ribbonX_endpoints hs i).1, (ribbonX_endpoints hs i).2, hn]

lemma ribbon_middle_velocity_zero {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ) :
    ribbonEndP true s 0 1 p = segmentScale s * (ribbonLambdaP s 1 p : ℂ) := by
  have hn : (nativeRoot3 s).re - (nativeRoot1 s).re ≠ 0 := by
    have hh := segmentScale_re hs.1
    change 2 < (nativeRoot3 s).re - (nativeRoot1 s).re at hh
    linarith
  change (ribbonXP s 1 p : ℂ) + I *
    ((((nativeRoot3 s).im - (nativeRoot1 s).im) /
      ((nativeRoot3 s).re - (nativeRoot1 s).re) * ribbonXP s 1 p + 0 * _) : ℝ) =
    (nativeRoot3 s - nativeRoot1 s) *
      ((ribbonXP s 1 p / ((nativeRoot3 s).re - (nativeRoot1 s).re) : ℝ) : ℂ)
  apply Complex.ext <;> simp only [add_re, add_im, mul_re, mul_im, I_re, I_im,
    ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, one_mul, mul_zero, sub_zero,
    zero_add, add_zero] <;> field_simp [hn]

lemma rootSegmentRoot_continuous {s : ℂ} (hs : 0 < s.im) : Continuous (rootSegmentRoot s) := by
  have hS : Continuous (fun t : ℝ => sqrt (segmentZeta s - (t : ℂ))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.differentiableAt_sqrt (Or.inr (by
        simp only [sub_im, ofReal_im, sub_zero]
        exact (segmentZeta_im_neg hs).ne))).continuousAt.comp
          (f := fun t : ℝ => segmentZeta s - (t : ℂ)) (by fun_prop)
  have hq : Continuous (fun t : ℝ => (segmentWeight t : ℂ)) := by
    unfold segmentWeight
    fun_prop
  exact (((continuous_const.mul continuous_const).mul continuous_const).mul hq).mul hS

lemma rootSegmentPeriod_eq_integralRoot (s : ℂ) :
    rootSegmentPeriod s = 2 * segmentScale s * (∫ t : ℝ in (0 : ℝ)..1, rootSegmentRoot s t) := by
  let c := (-I / ((Real.sqrt 3 : ℝ) : ℂ)) * segmentScale s * sqrt (segmentScale s)
  have hf : rootSegmentRoot s = fun t : ℝ => c * ((segmentWeight t : ℂ) *
      sqrt (segmentZeta s - (t : ℂ))) := by
    funext t
    dsimp [rootSegmentRoot, c]
    ring
  rw [hf, intervalIntegral.integral_const_mul]
  dsimp [rootSegmentPeriod, rootSegmentIntegral, c]
  ring

lemma ribbonDifferenceLimit_integral {s : ℂ} (hs : s ∈ note9FullDomain) :
    (∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s i p) =
      rootSegmentPeriod s := by
  have hLP : Continuous (ribbonLambdaP s 1) := by
    change Continuous (fun p => ribbonXP s 1 p /
      (ribbonAbscissa s (1 : Fin 3).succ - ribbonAbscissa s (1 : Fin 3).castSucc))
    unfold ribbonXP ribbonTheta
    fun_prop
  have hh := complex_compact_integral_reparam (rootSegmentRoot s)
    (rootSegmentRoot_continuous hs.1) (fun p => 1 - ribbonLambda s 1 p)
    (fun p => -ribbonLambdaP s 1 p) hLP.neg.continuousOn
    (fun p _ => by
      convert (hasDerivAt_const p (1 : ℝ)).sub (ribbonLambda_hasDerivAt s 1 p) using 1
      simp) 0
  rw [(ribbonLambda_endpoints hs 1).1, (ribbonLambda_endpoints hs 1).2] at hh
  simp only [sub_self, sub_zero, intervalIntegral.integral_same, zero_sub] at hh
  have he : (∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s 1 p) =
      -2 * segmentScale s *
        (∫ p : ℝ in (0 : ℝ)..1, (-ribbonLambdaP s 1 p) •
          rootSegmentRoot s (1 - ribbonLambda s 1 p)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    change 2 * rootSegmentRoot s (1 - ribbonLambda s 1 p) * ribbonEndP true s 0 1 p = _
    rw [ribbon_middle_velocity_zero hs]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  change (∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s 0 p) +
    ((∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s 1 p) +
      ∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s 2 p) = _
  have h0 : (∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s 0 p) = 0 := by
    simp [ribbonDifferenceLimit]
  have h2 : (∫ p : ℝ in (0 : ℝ)..1, ribbonDifferenceLimit s 2 p) = 0 := by
    simp [ribbonDifferenceLimit]
  rw [h0, h2, add_zero, zero_add, he, hh, rootSegmentPeriod_eq_integralRoot]
  ring

/-- The actual original contour, including its calibration and orientation,
is the actual root-segment expression. No PF solution ambiguity is used. -/
theorem originalJ_eq_rootSegment {s : ℂ} (hs : s ∈ note9FullDomain) :
    positiveNote9Period s = rootSegmentPeriod s := by
  have hh : Tendsto (fun e => ∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1, ribbonDifference s i e p)
      (𝓝[>] (0 : ℝ)) (𝓝 (rootSegmentPeriod s)) := by
    rw [← ribbonDifferenceLimit_integral hs]
    exact tendsto_finsetSum _ (fun i _ => ribbonDifference_integral_tendsto hs i)
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      (∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1, ribbonDifference s i e p) =
        positiveNote9Period s := by
    have hh : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), e < ribbonEpsilon s :=
      eventually_lt_nhds (ribbonEpsilon_pos hs.1)
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with e he he'
    exact (originalJ_eq_ribbonDifference hs he he'.le).symm
  have hc : Tendsto (fun e => ∑ i : Fin 3, ∫ p : ℝ in (0 : ℝ)..1, ribbonDifference s i e p)
      (𝓝[>] (0 : ℝ)) (𝓝 (positiveNote9Period s)) :=
    tendsto_const_nhds.congr' (hevent.mono fun e he => he.symm)
  exact tendsto_nhds_unique hc hh

end WP.Analysis.PainleveOriginalSchwarz
