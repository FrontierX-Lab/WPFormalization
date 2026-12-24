import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzOuterBoundaryArcs
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! The genuine compactified boundary and an actual strip-separation estimate.
This proves neither an interior image theorem nor global univalence. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveUnboundedSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods
open scoped Topology OnePoint

def realSchwarzBoundary (x : ℝ) : ℂ :=
  if x < -4 / 3 then negativeSchwarz x
  else if x ≤ 0 then middleSchwarzBoundary x else positiveSchwarz x

def originalSchwarzCurve : Set ℂ :=
  {z | z ∈ middleUpperSemicircle ∨ z ∈ positiveOuterArc ∨
    z ∈ negativeOuterArc ∨ z = infinitySchwarzValue}

def compactifiedSchwarzBoundary (x : OnePoint ℝ) : ℂ :=
  x.elim infinitySchwarzValue realSchwarzBoundary

theorem realSchwarzBoundary_upper_trace (x : ℝ) :
    Tendsto globalOriginalSchwarz (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (realSchwarzBoundary x)) := by
  by_cases hn : x < -4 / 3
  · simpa only [realSchwarzBoundary, ite_eq_left hn] using negativeSchwarz_upper_trace hn
  · by_cases hp : x ≤ 0
    · have hm : x ∈ middleClosed := ⟨le_of_not_gt hn, hp⟩
      simpa only [realSchwarzBoundary, ite_eq_right hn, ite_eq_left hp] using
        globalOriginalSchwarz_middle_upper_trace hm
    · simpa only [realSchwarzBoundary, ite_eq_right hn, ite_eq_right hp] using
        positiveSchwarz_upper_trace (lt_of_not_ge hp)

def boundaryLipschitzConstant : ℝ := 100000 * (Real.pi + 1)
lemma boundaryLipschitzConstant_pos : 0 < boundaryLipschitzConstant := by
  unfold boundaryLipschitzConstant
  positivity

lemma globalSchwarz_norm_sub_le {s t : ℂ} (hs : 0 < s.im) (ht : 0 < t.im) :
    ‖globalOriginalSchwarz s - globalOriginalSchwarz t‖ ≤
      boundaryLipschitzConstant * ‖s - t‖ := by
  let f' : ℂ → ℂ →L[ℂ] ℂ := fun q =>
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (globalSchwarzKernel q)
  have hf : ∀ q ∈ upperParameterDomain,
      HasFDerivWithinAt globalOriginalSchwarz (f' q) upperParameterDomain q := by
    intro q hq
    exact (globalOriginalSchwarz_hasDerivAt hq).hasFDerivAt.hasFDerivWithinAt
  have hb : ∀ q ∈ upperParameterDomain, ‖f' q‖ ≤ boundaryLipschitzConstant := by
    intro q hq
    simpa only [f', ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul,
      boundaryLipschitzConstant] using
      globalSchwarzKernel_norm_bound hq
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb globalH_convex ht hs

/-- The real trace inherits its continuity from an actual whole-H derivative
bound, rather than assuming a desired continuous boundary parameterization. -/
lemma realSchwarzBoundary_norm_sub_le (x y : ℝ) :
    ‖realSchwarzBoundary x - realSchwarzBoundary y‖ ≤ boundaryLipschitzConstant * ‖x - y‖ := by
  have hx := (realSchwarzBoundary_upper_trace x).comp (middleVertical_upper x)
  have hy := (realSchwarzBoundary_upper_trace y).comp (middleVertical_upper y)
  apply le_of_tendsto (hx.sub hy).norm
  filter_upwards [self_mem_nhdsWithin] with e he
  have hh := globalSchwarz_norm_sub_le (upperHorizontal_mem x he) (upperHorizontal_mem y he)
  have hd : ((x : ℂ) + I * (e : ℂ)) - ((y : ℂ) + I * (e : ℂ)) = ((x - y : ℝ) : ℂ) := by
    push_cast
    ring
  simpa only [hd, norm_real, Function.comp_def] using hh

lemma realSchwarzBoundary_lipschitz :
    LipschitzWith ⟨boundaryLipschitzConstant, boundaryLipschitzConstant_pos.le⟩
      realSchwarzBoundary := by
  rw [lipschitzWith_iff_norm_sub_le]
  exact realSchwarzBoundary_norm_sub_le

lemma realSchwarzBoundary_continuous : Continuous realSchwarzBoundary :=
  realSchwarzBoundary_lipschitz.continuous

lemma globalSchwarz_to_real_trace {s : ℂ} (hs : 0 < s.im) (x : ℝ) :
    ‖globalOriginalSchwarz s - realSchwarzBoundary x‖ ≤
      boundaryLipschitzConstant * ‖s - (x : ℂ)‖ := by
  have hpoint : Tendsto (fun e : ℝ => (x : ℂ) + I * (e : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (x : ℂ)) := (middleVertical_upper x).mono_right nhdsWithin_le_nhds
  have hx := (realSchwarzBoundary_upper_trace x).comp (middleVertical_upper x)
  have hconst : Tendsto (fun _ : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 s) := tendsto_const_nhds
  have hconstImage : Tendsto (fun _ : ℝ => globalOriginalSchwarz s) (𝓝[>] (0 : ℝ))
      (𝓝 (globalOriginalSchwarz s)) := tendsto_const_nhds
  have hleft := (hconstImage.sub hx).norm
  have hright := ((hconst.sub hpoint).norm).const_mul boundaryLipschitzConstant
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with e he
  exact globalSchwarz_norm_sub_le hs (upperHorizontal_mem x he)

lemma globalSchwarz_vertical_error {s : ℂ} (hs : 0 < s.im) :
    ‖globalOriginalSchwarz s - realSchwarzBoundary s.re‖ ≤ boundaryLipschitzConstant * s.im := by
  have hh := globalSchwarz_to_real_trace hs s.re
  have he : s - (s.re : ℂ) = (s.im : ℂ) * I := by apply Complex.ext <;> simp
  simpa only [he, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hs] using hh


lemma realBoundary_negative {x : ℝ} (hx : x < -4 / 3) :
    realSchwarzBoundary x = negativeSchwarz x := by
  simp only [realSchwarzBoundary, ite_eq_left hx]
lemma realBoundary_positive {x : ℝ} (hx : 0 < x) :
    realSchwarzBoundary x = positiveSchwarz x := by
  have hn : ¬x < -4 / 3 := by linarith
  simp only [realSchwarzBoundary, ite_eq_right hn, ite_eq_right (not_le.mpr hx)]
lemma realBoundary_middle {x : ℝ} (hx : x ∈ middleClosed) :
    realSchwarzBoundary x = middleSchwarzBoundary x := by
  have hn : ¬x < -4 / 3 := not_lt.mpr hx.1
  simp only [realSchwarzBoundary, ite_eq_right hn, ite_eq_left hx.2]

lemma realBoundary_mem_curve (x : ℝ) : realSchwarzBoundary x ∈ originalSchwarzCurve := by
  by_cases hn : x < -4 / 3
  · rw [realBoundary_negative hn]
    exact Or.inr (Or.inr (Or.inl (negativeSchwarz_mem_arc hn)))
  · by_cases hp : x ≤ 0
    · have hm : x ∈ middleClosed := ⟨le_of_not_gt hn, hp⟩
      rw [realBoundary_middle hm]
      exact Or.inl (middleSchwarz_mem_circle hm)
    · rw [realBoundary_positive (lt_of_not_ge hp)]
      exact Or.inr (Or.inl (positiveSchwarz_mem_arc (lt_of_not_ge hp)))

lemma realBoundary_ne_infinityValue (x : ℝ) : realSchwarzBoundary x ≠ infinitySchwarzValue := by
  intro he
  by_cases hn : x < -4 / 3
  · have hh := negativeSchwarz_mem_arc hn
    have hR := congrArg Complex.re he
    rw [realBoundary_negative hn, infinityValue_re] at hR
    linarith [hh.2.1]
  · by_cases hp : x ≤ 0
    · have hm : x ∈ middleClosed := ⟨le_of_not_gt hn, hp⟩
      have hh := middleSchwarz_mem_circle hm
      have hI := congrArg Complex.im he
      rw [realBoundary_middle hm] at hI
      linarith [hh.2, infinityValue_im_neg]
    · have hx : 0 < x := lt_of_not_ge hp
      have hh := positiveSchwarz_mem_arc hx
      have hR := congrArg Complex.re he
      rw [realBoundary_positive hx, infinityValue_re] at hR
      linarith [hh.2.2.1]

lemma realBoundary_injective : Function.Injective realSchwarzBoundary := by
  intro a b he
  by_cases ha : a < -4 / 3
  · rw [realBoundary_negative ha] at he
    by_cases hb : b < -4 / 3
    · rw [realBoundary_negative hb] at he
      exact negativeSchwarz_injOn ha hb he
    · by_cases hb0 : b ≤ 0
      · have hm : b ∈ middleClosed := ⟨le_of_not_gt hb, hb0⟩
        have hA := negativeSchwarz_mem_arc ha
        have hB := middleSchwarz_mem_circle hm
        have hI := congrArg Complex.im he
        rw [realBoundary_middle hm] at hI
        linarith [hA.2.2.2, hB.2]
      · have hbp : 0 < b := lt_of_not_ge hb0
        have hA := negativeSchwarz_mem_arc ha
        have hB := positiveSchwarz_mem_arc hbp
        have hR := congrArg Complex.re he
        rw [realBoundary_positive hbp] at hR
        linarith [hA.2.1, hB.2.2.1]
  · by_cases ha0 : a ≤ 0
    · have ham : a ∈ middleClosed := ⟨le_of_not_gt ha, ha0⟩
      rw [realBoundary_middle ham] at he
      by_cases hb : b < -4 / 3
      · have hA := middleSchwarz_mem_circle ham
        have hB := negativeSchwarz_mem_arc hb
        have hI := congrArg Complex.im he
        rw [realBoundary_negative hb] at hI
        linarith [hA.2, hB.2.2.2]
      · by_cases hb0 : b ≤ 0
        · have hbm : b ∈ middleClosed := ⟨le_of_not_gt hb, hb0⟩
          rw [realBoundary_middle hbm] at he
          exact middleSchwarz_injOn ham hbm he
        · have hbp : 0 < b := lt_of_not_ge hb0
          have hA := middleSchwarz_mem_circle ham
          have hB := positiveSchwarz_mem_arc hbp
          have hI := congrArg Complex.im he
          rw [realBoundary_positive hbp] at hI
          linarith [hA.2, hB.2.2.2]
    · have hap : 0 < a := lt_of_not_ge ha0
      rw [realBoundary_positive hap] at he
      by_cases hb : b < -4 / 3
      · have hA := positiveSchwarz_mem_arc hap
        have hB := negativeSchwarz_mem_arc hb
        have hR := congrArg Complex.re he
        rw [realBoundary_negative hb] at hR
        linarith [hA.2.2.1, hB.2.1]
      · by_cases hb0 : b ≤ 0
        · have hbm : b ∈ middleClosed := ⟨le_of_not_gt hb, hb0⟩
          have hA := positiveSchwarz_mem_arc hap
          have hB := middleSchwarz_mem_circle hbm
          have hI := congrArg Complex.im he
          rw [realBoundary_middle hbm] at hI
          linarith [hA.2.2.2, hB.2]
        · have hbp : 0 < b := lt_of_not_ge hb0
          rw [realBoundary_positive hbp] at he
          exact positiveSchwarz_injOn hap hbp he

lemma realBoundary_cocompact :
    Tendsto realSchwarzBoundary (cocompact ℝ) (𝓝 infinitySchwarzValue) := by
  have hneg : Tendsto realSchwarzBoundary atBot (𝓝 infinitySchwarzValue) := by
    apply negativeSchwarz_infinity.congr'
    filter_upwards [Filter.eventually_lt_atBot (-4 / 3 : ℝ)] with x hx
    exact (realBoundary_negative hx).symm
  have hpos : Tendsto realSchwarzBoundary atTop (𝓝 infinitySchwarzValue) := by
    apply positiveSchwarz_infinity.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (realBoundary_positive hx).symm
  rw [cocompact_eq_atBot_atTop]
  exact hneg.sup hpos

theorem compactifiedSchwarzBoundary_continuous : Continuous compactifiedSchwarzBoundary := by
  apply (OnePoint.continuous_iff compactifiedSchwarzBoundary).mpr
  constructor
  · change Tendsto realSchwarzBoundary (coclosedCompact ℝ) (𝓝 infinitySchwarzValue)
    simpa only [coclosedCompact_eq_cocompact] using realBoundary_cocompact
  · exact realSchwarzBoundary_continuous

lemma compactifiedSchwarzBoundary_mem_curve (x : OnePoint ℝ) :
    compactifiedSchwarzBoundary x ∈ originalSchwarzCurve := by
  induction x using OnePoint.rec with
  | infty => exact Or.inr (Or.inr (Or.inr rfl))
  | coe x => exact realBoundary_mem_curve x

theorem compactifiedSchwarzBoundary_injective : Function.Injective compactifiedSchwarzBoundary := by
  intro a b he
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => exact False.elim ((realBoundary_ne_infinityValue b) he.symm)
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact False.elim ((realBoundary_ne_infinityValue a) he)
    | coe b => exact congrArg (fun x : ℝ => (x : OnePoint ℝ)) (realBoundary_injective he)

theorem compactifiedSchwarzBoundary_surjOn :
    SurjOn compactifiedSchwarzBoundary univ originalSchwarzCurve := by
  intro z hz
  rcases hz with hz | hz | hz | hz
  · rw [← middleSchwarz_image] at hz
    obtain ⟨x, hx, he⟩ := hz
    exact ⟨(x : OnePoint ℝ), mem_univ _, (realBoundary_middle hx).trans he⟩
  · rw [← positiveSchwarz_image] at hz
    obtain ⟨x, hx, he⟩ := hz
    exact ⟨(x : OnePoint ℝ), mem_univ _, (realBoundary_positive hx).trans he⟩
  · rw [← negativeSchwarz_image] at hz
    obtain ⟨x, hx, he⟩ := hz
    exact ⟨(x : OnePoint ℝ), mem_univ _, (realBoundary_negative hx).trans he⟩
  · exact ⟨∞, mem_univ _, hz.symm⟩

def actualBoundaryHomeomorph : OnePoint ℝ ≃ₜ originalSchwarzCurve :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun x : OnePoint ℝ => (⟨compactifiedSchwarzBoundary x,
      compactifiedSchwarzBoundary_mem_curve x⟩ : originalSchwarzCurve))
    ⟨fun _ _ he => compactifiedSchwarzBoundary_injective (congrArg Subtype.val he),
      fun z => by
        obtain ⟨x, _hx, he⟩ := compactifiedSchwarzBoundary_surjOn z.property
        exact ⟨x, Subtype.ext he⟩⟩)
    (compactifiedSchwarzBoundary_continuous.subtype_mk _)

@[simp] theorem actualBoundaryHomeomorph_val (x : OnePoint ℝ) :
    (actualBoundaryHomeomorph x).val = compactifiedSchwarzBoundary x := rfl


lemma realBoundary_im_ne_zero {x : ℝ} (h0 : x ≠ 0) (hminus : x ≠ -4 / 3) :
    (realSchwarzBoundary x).im ≠ 0 := by
  by_cases hn : x < -4 / 3
  · rw [realBoundary_negative hn]
    exact (negativeSchwarz_mem_arc hn).2.2.2.ne
  · by_cases hp : x ≤ 0
    · have hm : x ∈ middleOpen :=
        ⟨lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hminus), lt_of_le_of_ne hp h0⟩
      rw [realBoundary_middle ⟨hm.1.le, hm.2.le⟩]
      exact (middleSchwarz_open_parts hm).2.2.ne'
    · rw [realBoundary_positive (lt_of_not_ge hp)]
      exact (positiveSchwarz_mem_arc (lt_of_not_ge hp)).2.2.2.ne

lemma globalSchwarz_tail_im : ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, 0 < s.im → R ≤ ‖s‖ →
    (1 / 2 : ℝ) < |(globalOriginalSchwarz s).im| := by
  obtain ⟨R, hR, hb⟩ := globalOriginalSchwarz_infinity_uniform (1 / 10) (by norm_num)
  refine ⟨R, hR, ?_⟩
  intro s hs hn
  have hh := hb s hs hn
  have hI := Complex.abs_im_le_norm (globalOriginalSchwarz s - infinitySchwarzValue)
  rw [sub_im, infinityValue_im] at hI
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  have hdiff := le_abs_self ((globalOriginalSchwarz s).im - -Real.sqrt 3 / 2)
  have hi : (globalOriginalSchwarz s).im < -(1 / 2 : ℝ) := by nlinarith
  rw [abs_of_neg (lt_trans hi (by norm_num : -(1 / 2 : ℝ) < 0))]
  linarith

def avoidedRealSet (e R : ℝ) : Set ℝ :=
  {x | |x| ≤ R ∧ e / 2 ≤ |x| ∧ e / 2 ≤ |x + 4 / 3|}

lemma avoidedRealSet_compact (e R : ℝ) : IsCompact (avoidedRealSet e R) := by
  have hc : IsClosed (avoidedRealSet e R) :=
    (isClosed_le continuous_abs continuous_const).inter
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_const (continuous_abs.comp (continuous_id.add_const (4 / 3 : ℝ)))))
  exact (isCompact_Icc : IsCompact (Icc (-R) R)).of_isClosed_subset hc
    (fun _ hx => abs_le.mp hx.1)

lemma avoidedRealSet_im_lower {e : ℝ} (he : 0 < e) (R : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ avoidedRealSet e R, m ≤ |(realSchwarzBoundary x).im| := by
  let g : ℝ → ℝ := fun x => |(realSchwarzBoundary x).im|
  have hg : Continuous g := continuous_abs.comp
    (Complex.continuous_im.comp realSchwarzBoundary_continuous)
  have hp (x : ℝ) (hx : x ∈ avoidedRealSet e R) : 0 < g x := by
    have h0 : x ≠ 0 := by intro h; simp [h] at hx; linarith [hx.2.1]
    have hm : x ≠ -4 / 3 := by intro h; simp [h] at hx; linarith [hx.2.2]
    exact abs_pos.mpr (realBoundary_im_ne_zero h0 hm)
  have hInv : ContinuousOn (fun x => (g x)⁻¹) (avoidedRealSet e R) :=
    hg.continuousOn.inv₀ (fun x hx => (hp x hx).ne')
  obtain ⟨M, hM⟩ := (avoidedRealSet_compact e R).exists_bound_of_continuousOn hInv
  have hd : 0 < |M| + 1 := by positivity
  refine ⟨1 / (|M| + 1), div_pos zero_lt_one hd, ?_⟩
  intro x hx
  have hh := hM x hx
  have hpos := hp x hx
  have hi : (g x)⁻¹ < |M| + 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)] at hh
    linarith [le_abs_self M]
  have hmul := mul_lt_mul_of_pos_left hi hpos
  rw [mul_inv_cancel₀ hpos.ne'] at hmul
  apply (div_le_iff₀ hd).mpr
  dsimp [g] at hmul ⊢
  linarith

lemma norm_separates_real_part {s : ℂ} {e : ℝ} (hs : 0 < s.im) (_he : 0 < e)
    (hn : e ≤ ‖s‖) (hi : s.im < e / 4) : e / 2 ≤ |s.re| := by
  have hh := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_pos hs] at hh
  linarith

/-- Correct universal strip statement, separately specified from printed (67).
Every margin is supplied by the same actual global periods and boundary map. -/
theorem actualSchwarz_strip_separation (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℂ, 0 < s.im → e ≤ ‖s‖ → e ≤ ‖s + 4 / 3‖ →
      s.im < d → d < |(globalOriginalSchwarz s).im| := by
  obtain ⟨R, hR, htail⟩ := globalSchwarz_tail_im
  obtain ⟨m, hm, hmargin⟩ := avoidedRealSet_im_lower he R
  let d := min (e / 4) (min (1 / 4) (m / (2 * (boundaryLipschitzConstant + 1))))
  have hC := boundaryLipschitzConstant_pos
  have hCp : 0 < boundaryLipschitzConstant + 1 := by linarith
  have hd : 0 < d := lt_min (by positivity)
    (lt_min (by norm_num) (div_pos hm (mul_pos (by norm_num) hCp)))
  have hdE : d ≤ e / 4 := min_le_left _ _
  have hdQuarter : d ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdM : d ≤ m / (2 * (boundaryLipschitzConstant + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd, ?_⟩
  intro s hs hn0 hnm hi
  by_cases hlarge : R ≤ ‖s‖
  · have hh := htail s hs hlarge
    linarith
  · have hx : s.re ∈ avoidedRealSet e R := by
      refine ⟨(Complex.abs_re_le_norm s).trans (le_of_not_ge hlarge),
        norm_separates_real_part hs he hn0 (hi.trans_le hdE), ?_⟩
      have hs' : 0 < (s + (4 / 3 : ℂ)).im := by simpa using hs
      have hi' : (s + (4 / 3 : ℂ)).im < e / 4 := by simpa using hi.trans_le hdE
      simpa using norm_separates_real_part hs' he hnm hi'
    have hmκ := hmargin s.re hx
    have hErr := globalSchwarz_vertical_error hs
    have hIm := Complex.abs_im_le_norm (globalOriginalSchwarz s - realSchwarzBoundary s.re)
    rw [sub_im] at hIm
    have hRev : |(realSchwarzBoundary s.re).im - (globalOriginalSchwarz s).im| ≤
        boundaryLipschitzConstant * s.im := by rw [abs_sub_comm]; exact hIm.trans hErr
    have htri : |(realSchwarzBoundary s.re).im| ≤
        |(realSchwarzBoundary s.re).im - (globalOriginalSchwarz s).im| +
          |(globalOriginalSchwarz s).im| := by
      simpa only [sub_add_cancel, Real.norm_eq_abs] using norm_add_le
        ((realSchwarzBoundary s.re).im - (globalOriginalSchwarz s).im)
        ((globalOriginalSchwarz s).im)
    have hBudget := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hCp)).mp hdM
    have hCE : boundaryLipschitzConstant * s.im < boundaryLipschitzConstant * d :=
      mul_lt_mul_of_pos_left hi hC
    by_contra! hbad
    nlinarith

/-- Diagnostic for the literal printed small-neighborhood conditions in (67),
where s-minus is s+4/3. This is not a proof of the printed supremum inequality. -/
theorem printed67_neighborhoods_empty {e : ℝ} (he : e < 2 / 3) :
    {s : ℂ | ‖s‖ < e ∧ ‖s + 4 / 3‖ < e} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hh := norm_sub_le (s + (4 / 3 : ℂ)) s
  rw [show s + (4 / 3 : ℂ) - s = 4 / 3 by ring] at hh
  norm_num at hh
  linarith [hs.1, hs.2]

end WP.Analysis.PainleveUnboundedSchwarz
