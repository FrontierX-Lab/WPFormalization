import Papers.WP.Proof.Analysis.Painleve.CCH.NativeExpandedLowerContour

/-! Genuine joint differentiability and endpoint sheet matching of the expanding lift. -/
noncomputable section
namespace WP.Analysis.PainleveNativeExpandedLower
open Complex Set Filter PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeContourVariation
open scoped Topology
open ComplexOrder

lemma expandedArcRoot_continuous {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Continuous (fun v : ℝ × ℝ => expandedArcRoot s v.1 v.2) := by
  have hu : Continuous (fun v : ℝ × ℝ => expandedArc v.1 v.2) := by
    unfold expandedArc expandedCenter expandedRadius expandedA expandedB contourWeight lowerArcPhase
    fun_prop
  have hw : Continuous (fun v : ℝ × ℝ => expandedAuxRadicand v.1 v.2) := by
    unfold expandedAuxRadicand expandedCenter expandedRadius expandedA expandedB contourWeight
    fun_prop
  have hv : Continuous (fun v : ℝ × ℝ => expandedAuxRoot v.1 v.2) := by
    unfold expandedAuxRoot
    apply Continuous.mul (by fun_prop)
    exact continuous_iff_continuousAt.mpr fun v =>
      (Complex.continuousAt_sqrt (Or.inl (expandedAuxRadicand_real_pos v.1 v.2).le)).comp
        (f := fun w : ℝ × ℝ => expandedAuxRadicand w.1 w.2) hw.continuousAt
  have hq : Continuous (fun v : ℝ × ℝ => expandedRatio s v.1 v.2) := by
    unfold expandedRatio nativeCubic
    exact (((hu.pow 3).div_const 3).add (hu.pow 2) |>.add continuous_const).div
      (((hu.pow 3).div_const 3).add (hu.pow 2) |>.add continuous_const)
        (fun v => expanded_cubic_ne_zero v.1 v.2)
  unfold expandedArcRoot expandedReferenceRoot
  apply Continuous.mul ((hu.neg.mul hv).div_const _)
  exact continuous_iff_continuousAt.mpr fun v =>
    (Complex.continuousAt_sqrt (Or.inl
      (le_of_lt (lt_trans (by norm_num) (expandedRatio_real_lower hs v.1 v.2))))).comp
        (f := fun w : ℝ × ℝ => expandedRatio s w.1 w.2) hq.continuousAt

lemma expandedLineRoot_continuous {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Continuous (fun v : ℝ × ℝ => expandedLineRoot s v.1 v.2) := by
  have hu : Continuous (fun v : ℝ × ℝ => expandedLine v.1 v.2) := by
    unfold expandedLine expandedA expandedB contourWeight
    fun_prop
  have hq : Continuous (fun v : ℝ × ℝ => nativeCubic (expandedLine v.1 v.2) s) := by
    unfold nativeCubic
    fun_prop
  unfold expandedLineRoot
  apply Continuous.neg
  exact continuous_iff_continuousAt.mpr fun v =>
    (Complex.continuousAt_sqrt (Or.inr
      (by rw [expandedLine_cubic_im]; exact hs.1.ne'))).comp hq.continuousAt

/-- Actual root differentiability after any differentiable real coordinate substitution. -/
lemma expandedArcRoot_comp_differentiable {s : ℂ} (hs : s ∈ lowerContourDomain)
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    Differentiable ℝ (fun y => expandedArcRoot s (a y) (b y)) := by
  have hu : Differentiable ℝ (fun y => expandedArc (a y) (b y)) := by
    unfold expandedArc expandedCenter expandedRadius expandedA expandedB contourWeight lowerArcPhase
    fun_prop
  have hw : Differentiable ℝ (fun y => expandedAuxRadicand (a y) (b y)) := by
    unfold expandedAuxRadicand expandedCenter expandedRadius expandedA expandedB contourWeight
    fun_prop
  have hv : Differentiable ℝ (fun y => expandedAuxRoot (a y) (b y)) := by
    unfold expandedAuxRoot
    intro y
    have he : DifferentiableAt ℝ
        (fun z => exp (-((Real.pi : ℂ) * I) * b z / 2)) y := by fun_prop
    have hsq : DifferentiableAt ℝ Complex.sqrt (expandedAuxRadicand (a y) (b y)) :=
      (Complex.differentiableAt_sqrt
        (Or.inl (expandedAuxRadicand_real_pos (a y) (b y)))).restrictScalars ℝ
    have hsfun : DifferentiableAt ℝ
        (fun z => sqrt (expandedAuxRadicand (a z) (b z))) y := by
      simpa only [Function.comp_def] using
        hsq.comp y (f := fun z => expandedAuxRadicand (a z) (b z)) (hw y)
    exact he.mul hsfun
  have hF (q : ℂ) : Differentiable ℝ
      (fun y => nativeCubic (expandedArc (a y) (b y)) q) := by
    unfold nativeCubic
    exact (((hu.pow 3).div_const 3).add (hu.pow 2)).add_const q
  have hq : Differentiable ℝ (fun y => expandedRatio s (a y) (b y)) :=
    (hF s).div (hF 0) (fun y => expanded_cubic_ne_zero (a y) (b y))
  unfold expandedArcRoot expandedReferenceRoot
  intro y
  have hsq : DifferentiableAt ℝ Complex.sqrt (expandedRatio s (a y) (b y)) :=
    (Complex.differentiableAt_sqrt (Or.inl
      (lt_trans (by norm_num) (expandedRatio_real_lower hs (a y) (b y))))).restrictScalars ℝ
  have hsfun : DifferentiableAt ℝ (fun z => sqrt (expandedRatio s (a z) (b z))) y := by
    simpa only [Function.comp_def] using
      hsq.comp y (f := fun z => expandedRatio s (a z) (b z)) (hq y)
  exact (((hu y).neg.mul (hv y)).div_const _).mul hsfun

lemma expandedLineRoot_comp_differentiable {s : ℂ} (hs : s ∈ lowerContourDomain)
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    Differentiable ℝ (fun y => expandedLineRoot s (a y) (b y)) := by
  have hu : Differentiable ℝ (fun y => expandedLine (a y) (b y)) := by
    unfold expandedLine expandedA expandedB contourWeight
    fun_prop
  have hq : Differentiable ℝ (fun y => nativeCubic (expandedLine (a y) (b y)) s) := by
    unfold nativeCubic
    exact (((hu.pow 3).div_const 3).add (hu.pow 2)).add_const s
  unfold expandedLineRoot
  intro y
  have hsl : nativeCubic (expandedLine (a y) (b y)) s ∈ slitPlane :=
    Or.inr (by rw [expandedLine_cubic_im]; exact hs.1.ne')
  exact (((Complex.differentiableAt_sqrt hsl).restrictScalars ℝ).comp y (hq y)).neg

lemma expandedAuxRoot_zero (x : ℝ) :
    expandedAuxRoot x 0 = ((Real.sqrt (expandedB x + 3) : ℝ) : ℂ) := by
  have hr : expandedAuxRadicand x 0 = ((expandedB x + 3 : ℝ) : ℂ) := by
    simp only [expandedAuxRadicand, Complex.ofReal_zero, mul_zero, exp_zero, mul_one]
    dsimp [expandedRadius, expandedCenter]
    push_cast
    ring
  have hn : (0 : ℂ) ≤ ((expandedB x + 3 : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [(expanded_real_bounds x).2.1] : (0 : ℝ) ≤ expandedB x + 3)
  simp only [expandedAuxRoot, Complex.ofReal_zero, mul_zero, zero_div, exp_zero, one_mul,
    hr, Complex.sqrt_of_nonneg hn, Complex.ofReal_re]

lemma expandedAuxRoot_one (x : ℝ) :
    expandedAuxRoot x 1 = -I * ((Real.sqrt (-expandedA x - 3) : ℝ) : ℂ) := by
  have hr : expandedAuxRadicand x 1 = ((-expandedA x - 3 : ℝ) : ℂ) := by
    simp only [expandedAuxRadicand, Complex.ofReal_one, mul_one, exp_pi_mul_I, mul_neg_one]
    dsimp [expandedRadius, expandedCenter]
    push_cast
    ring
  have hn : (0 : ℂ) ≤ ((-expandedA x - 3 : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [(expanded_real_bounds x).1] : (0 : ℝ) ≤ -expandedA x - 3)
  have he : exp (-((Real.pi : ℂ) * I) * (1 : ℂ) / 2) = -I := by
    rw [show -((Real.pi : ℂ) * I) * 1 / 2 = -((Real.pi : ℂ) / 2 * I) by ring,
      exp_neg, exp_pi_div_two_mul_I]
    norm_num
  rw [expandedAuxRoot, Complex.ofReal_one, he, hr, Complex.sqrt_of_nonneg hn,
    Complex.ofReal_re]

lemma expandedArcRoot_zero_re_neg {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    (expandedArcRoot s x 0).re < 0 := by
  have he : expandedReferenceRoot x 0 =
      ((-expandedB x * Real.sqrt (expandedB x + 3) / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [expandedReferenceRoot, (expanded_coordinates_endpoints x).2.2.1, expandedAuxRoot_zero]
    push_cast
    ring
  have hb := (expanded_real_bounds x).2.1
  have hc : -expandedB x * Real.sqrt (expandedB x + 3) / Real.sqrt 3 < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    · exact Real.sqrt_pos.mpr (by norm_num)
  have hsq := lowerSqrt_re_pos_of_re_pos
    (lt_trans (by norm_num) (expandedRatio_real_lower hs x 0))
  rw [expandedArcRoot, he]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_neg_of_pos hc hsq

lemma expandedArcRoot_one_im_neg {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    (expandedArcRoot s x 1).im < 0 := by
  have he : expandedReferenceRoot x 1 =
      ((expandedA x * Real.sqrt (-expandedA x - 3) / Real.sqrt 3 : ℝ) : ℂ) * I := by
    rw [expandedReferenceRoot, (expanded_coordinates_endpoints x).2.2.2, expandedAuxRoot_one]
    push_cast
    ring
  have ha := (expanded_real_bounds x).1
  have hc : expandedA x * Real.sqrt (-expandedA x - 3) / Real.sqrt 3 < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    · exact Real.sqrt_pos.mpr (by norm_num)
  have hsq := lowerSqrt_re_pos_of_re_pos
    (lt_trans (by norm_num) (expandedRatio_real_lower hs x 1))
  rw [expandedArcRoot, he]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  exact mul_neg_of_neg_of_pos hc hsq

lemma expandedLineRoot_signs {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    (expandedLineRoot s x p).re < 0 ∧ (expandedLineRoot s x p).im < 0 := by
  have hi : 0 < (nativeCubic (expandedLine x p) s).im := by
    rw [expandedLine_cubic_im]
    exact hs.1
  exact ⟨neg_neg_of_pos (lowerSqrt_re_pos_of_im_pos hi),
    neg_neg_of_pos (lowerSqrt_im_pos_of_im_pos hi)⟩

/-- The same actual negative branch joins at b(x). -/
theorem expanded_join {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    expandedLineRoot s x 1 = expandedArcRoot s x 0 := by
  have hl := expandedLineRoot_square s x 1
  have ha := expandedArcRoot_square s x 0
  rw [(expanded_coordinates_endpoints x).2.1] at hl
  rw [(expanded_coordinates_endpoints x).2.2.1] at ha
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hl.trans ha.symm) with he | he
  · exact he
  · have hh := congrArg Complex.re he
    simp only [Complex.neg_re] at hh
    linarith [(expandedLineRoot_signs hs x 1).1, expandedArcRoot_zero_re_neg hs x]

/-- The actual negative-imaginary base sheet closes at a(x). -/
theorem expanded_closed {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    expandedArcRoot s x 1 = expandedLineRoot s x 0 := by
  have hl := expandedLineRoot_square s x 0
  have ha := expandedArcRoot_square s x 1
  rw [(expanded_coordinates_endpoints x).1] at hl
  rw [(expanded_coordinates_endpoints x).2.2.2] at ha
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (ha.trans hl.symm) with he | he
  · exact he
  · have hh := congrArg Complex.im he
    simp only [Complex.neg_im] at hh
    linarith [(expandedLineRoot_signs hs x 0).2, expandedArcRoot_one_im_neg hs x]

end WP.Analysis.PainleveNativeExpandedLower
