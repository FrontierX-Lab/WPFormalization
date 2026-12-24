import Papers.WP.Proof.Analysis.Painleve.CCH.OriginalComplementaryRootSheet

/-! The genuine complementary cut ribbon, with the original eight joins.
No homology or cycle equality is supplied as a hypothesis. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveSchwarzMiddle
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open scoped Topology

def complementaryLine (s : ℂ) (x : ℝ) : ℝ :=
  (nativeRoot2 s).im + (hatSegmentScale s).im / (hatSegmentScale s).re *
    (x - (nativeRoot2 s).re)
def complementaryBump (x : ℝ) : ℝ := 36 - x ^ 2
def complementaryUpper (i : Fin 8) : Bool := decide (3 ≤ i.val ∧ i.val ≤ 6)
def complementaryEpsilon (s : ℂ) : ℝ := min (1 / 1000) (-(nativeRoot1 s).im / 1000)
def complementaryGraph (upper : Bool) (s : ℂ) (e x : ℝ) : ℂ :=
  (x : ℂ) + I * ((complementaryLine s x +
    (if upper then e else -e) * complementaryBump x : ℝ) : ℂ)
def complementaryTarget (s : ℂ) (e : ℝ) (i : Fin 8) (t : ℝ) : ℂ :=
  complementaryGraph (complementaryUpper i) s e (hatCoordinate i t).re
def complementaryRibbon (s : ℂ) (e : ℝ) (i : Fin 8) (l t : ℝ) : ℂ :=
  hatCoordinate i t + (contourWeight l : ℂ) *
    (complementaryTarget s e i t - hatCoordinate i t)

lemma complementaryLine_on_segment {s : ℂ} (hs : 0 < s.im) (t : ℝ) :
    complementaryLine s (hatSegmentPoint s t).re = (hatSegmentPoint s t).im := by
  rw [hatSegmentPoint_re, hatSegmentPoint_im]
  unfold complementaryLine
  field_simp [(hatSegmentScale_re_pos hs).ne']
  simp only [hatSegmentScale, sub_re, sub_im]
  ring

lemma complementaryLine_pos_of_nonpos {s : ℂ} (hs : 0 < s.im) {x : ℝ}
    (hx : x ≤ 0) : 0 < complementaryLine s x := by
  let t := (x - (nativeRoot2 s).re) / (hatSegmentScale s).re
  have he : (hatSegmentPoint s t).re = x := by
    rw [hatSegmentPoint_re]
    dsimp [t]
    field_simp [(hatSegmentScale_re_pos hs).ne']
    simp only [hatSegmentScale, sub_re]
    ring
  rw [← he, complementaryLine_on_segment hs]
  exact hatSegmentPoint_axis_side hs (by rwa [he])

lemma complementaryEpsilon_pos {s : ℂ} (hs : 0 < s.im) :
    0 < complementaryEpsilon s :=
  lt_min (by norm_num) (div_pos (neg_pos.mpr (nativeRoots_locations hs).1) (by norm_num))

lemma complementaryBump_on_segment {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < complementaryBump (hatSegmentPoint s t).re := by
  have hn := hatSegmentPoint_norm hs ht
  have ha := abs_re_le_norm (hatSegmentPoint s t)
  have hb := abs_le.mp (ha.trans hn.le)
  dsimp [complementaryBump]
  nlinarith

lemma hatCoordinate_re_bounds (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -6 ≤ (hatCoordinate i t).re ∧ (hatCoordinate i t).re ≤ 6 := by
  fin_cases i <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im] <;>
    constructor <;> linarith [ht.1, ht.2]

/-- The original lower and upper banks are genuinely on opposite sides of the cut. -/
lemma hatCoordinate_relative_cut {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 8)
    {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hx : (hatCoordinate i t).re = (hatSegmentPoint s v).re) :
    if complementaryUpper i then
      (hatSegmentPoint s v).im < (hatCoordinate i t).im
    else (hatCoordinate i t).im < (hatSegmentPoint s v).im := by
  have hn := hatSegmentPoint_norm hs hv
  have hr := abs_le.mp ((abs_re_le_norm (hatSegmentPoint s v)).trans hn.le)
  have hi := abs_le.mp ((abs_im_le_norm (hatSegmentPoint s v)).trans hn.le)
  fin_cases i <;> norm_num [complementaryUpper]
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    have ha := hatSegmentPoint_axis_side hs.1
      (show (hatSegmentPoint s v).re ≤ 0 by
        norm_num [hatCoordinate, hatVertex, mul_re, mul_im] at hx
        linarith)
    nlinarith [ht.1]
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im] at hx
    linarith
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    linarith
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im] at hx
    linarith
  · norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    apply hatSegmentPoint_axis_side hs.1
    norm_num [hatCoordinate, hatVertex, mul_re, mul_im] at hx
    linarith [ht.2]

lemma complementaryRibbon_off_segment {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he : 0 < e) (i : Fin 8) (l : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    complementaryRibbon s e i l t ∉ hatSegmentSet s := by
  intro hu
  obtain ⟨v, hv, hve⟩ := hu
  have hw := contourWeight_mem l
  have hx : (hatCoordinate i t).re = (hatSegmentPoint s v).re := by
    have hh := congrArg Complex.re hve
    simpa [complementaryRibbon, complementaryTarget, complementaryGraph] using hh.symm
  have hy := hatCoordinate_relative_cut hs i ht hv hx
  have hb := complementaryBump_on_segment hs hv
  have hgi := complementaryLine_on_segment hs.1 v
  have hh := congrArg Complex.im hve
  simp only [complementaryRibbon, complementaryTarget, complementaryGraph,
    add_im, mul_im, ofReal_im, zero_mul, ofReal_re, I_re, I_im,
    one_mul, add_zero, sub_im, sub_re] at hh
  rw [hx, hgi] at hh
  cases hbU : complementaryUpper i
  · rw [hbU] at hy hh
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hy hh
    have htarget : (hatSegmentPoint s v).im + -e *
        complementaryBump (hatSegmentPoint s v).re < (hatSegmentPoint s v).im := by
      nlinarith [mul_pos he hb]
    have hc := strict_convex_combination hy htarget hw
    nlinarith
  · rw [hbU] at hy hh
    simp only [↓reduceIte, zero_add] at hy hh
    have htarget : (hatSegmentPoint s v).im < (hatSegmentPoint s v).im + e *
        complementaryBump (hatSegmentPoint s v).re := by
      nlinarith [mul_pos he hb]
    have hc := strict_convex_combination (neg_lt_neg hy) (neg_lt_neg htarget) hw
    nlinarith

lemma complementaryRibbon_slit {s : ℂ} (hs : 0 < s.im) {e : ℝ}
    (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) (i : Fin 8) (l : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    complementaryRibbon s e i l t - nativeRoot1 s ∈ slitPlane := by
  have hw := contourWeight_mem l
  have hx := hatCoordinate_re_bounds i ht
  have hsmall : e ≤ -(nativeRoot1 s).im / 1000 :=
    he.trans (min_le_right _ _)
  by_cases hr : (nativeRoot1 s).re < (hatCoordinate i t).re
  · left
    simpa [complementaryRibbon, complementaryTarget, complementaryGraph] using
      sub_pos.mpr hr
  · have hr' : (hatCoordinate i t).re ≤ (nativeRoot1 s).re := le_of_not_gt hr
    have hy : 0 ≤ (hatCoordinate i t).im := by
      rcases hatCoordinate_upper_or_right i ht with h | h
      · linarith [(nativeRoots_locations hs).2.1]
      · exact h
    have hg := complementaryLine_pos_of_nonpos hs (show (hatCoordinate i t).re ≤ 0 by
      linarith [(nativeRoots_locations hs).2.1])
    have hb : 0 ≤ complementaryBump (hatCoordinate i t).re ∧
        complementaryBump (hatCoordinate i t).re ≤ 36 := by
      dsimp [complementaryBump]
      constructor <;> nlinarith [sq_nonneg (hatCoordinate i t).re]
    have hT : (nativeRoot1 s).im < (complementaryTarget s e i t).im := by
      simp only [complementaryTarget, complementaryGraph, add_im, ofReal_im,
        zero_add, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul]
      split_ifs
      · nlinarith [(nativeRoots_locations hs).1, mul_nonneg he0.le hb.1]
      · nlinarith [(nativeRoots_locations hs).1,
          mul_le_mul_of_nonneg_left hb.2 he0.le]
    right
    have hH : (complementaryRibbon s e i l t).im > (nativeRoot1 s).im := by
      change (nativeRoot1 s).im < _
      simp only [complementaryRibbon, add_im, mul_im, ofReal_re, ofReal_im,
        zero_mul, add_zero, sub_im]
      have hbase : (nativeRoot1 s).im < (hatCoordinate i t).im := by
        linarith [(nativeRoots_locations hs).1]
      have hh := strict_convex_combination (neg_lt_neg hbase) (neg_lt_neg hT) hw
      linarith
    exact (sub_pos.mpr hH).ne'

lemma complementaryRibbon_analytic {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) (i : Fin 8) (l : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (hatCutRoot s) (complementaryRibbon s e i l t) :=
  hatCutRoot_analytic ⟨complementaryRibbon_off_segment hs he0 i l ht,
    complementaryRibbon_slit hs.1 he0 he i l ht⟩

def complementaryGraphP (upper : Bool) (s : ℂ) (e x : ℝ) : ℂ :=
  1 + I * (((hatSegmentScale s).im / (hatSegmentScale s).re +
    (if upper then e else -e) * (-2 * x) : ℝ) : ℂ)
def complementaryTargetP (s : ℂ) (e : ℝ) (i : Fin 8) (t : ℝ) : ℂ :=
  ((hatVelocity i).re : ℂ) *
    complementaryGraphP (complementaryUpper i) s e (hatCoordinate i t).re

lemma complementaryGraph_hasDerivAt (upper : Bool) (s : ℂ) (e x : ℝ) :
    HasDerivAt (complementaryGraph upper s e) (complementaryGraphP upper s e x) x := by
  have hg : HasDerivAt (complementaryLine s)
      ((hatSegmentScale s).im / (hatSegmentScale s).re) x := by
    convert (((hasDerivAt_id x).sub_const (nativeRoot2 s).re).const_mul
      ((hatSegmentScale s).im / (hatSegmentScale s).re)).const_add (nativeRoot2 s).im
      using 1 <;> first | rfl | norm_num
  have hb : HasDerivAt complementaryBump (-2 * x) x := by
    convert (hasDerivAt_const x (36 : ℝ)).sub ((hasDerivAt_id x).pow 2) using 1
    · rfl
    · simp
  have hh := (hasDerivAt_id x).ofReal_comp.add
    ((hg.add (hb.const_mul (if upper then e else -e))).ofReal_comp.const_mul I)
  convert hh using 1
  · rfl
  · simp [complementaryGraphP]

lemma complementaryTarget_hasDerivAt (s : ℂ) (e : ℝ) (i : Fin 8) (t : ℝ) :
    HasDerivAt (complementaryTarget s e i) (complementaryTargetP s e i t) t := by
  have hx := complex_re_hasDerivAt (hatCoordinate_hasDerivAt i t)
  have hh := (complementaryGraph_hasDerivAt (complementaryUpper i) s e
    (hatCoordinate i t).re).scomp t hx
  convert hh using 1
  · rfl
  · simp [complementaryTargetP, Complex.real_smul]

lemma complementaryTarget_joins (s : ℂ) (e : ℝ) (i : Fin 7) :
    complementaryTarget s e i.castSucc 1 = complementaryTarget s e i.succ 0 := by
  fin_cases i <;> norm_num [complementaryTarget, complementaryGraph, complementaryUpper,
    hatCoordinate, hatVertex, mul_re, mul_im, complementaryBump]

lemma complementaryTarget_closed (s : ℂ) (e : ℝ) :
    complementaryTarget s e 7 1 = complementaryTarget s e 0 0 := by
  norm_num [complementaryTarget, complementaryGraph, complementaryUpper,
    hatCoordinate, hatVertex, mul_re, mul_im]

/-- A genuine deformation of all original eight pieces. Every point stays on
its ordinary calibrated sheet, and the two changing-bank joins have zero bump. -/
theorem actualHatPeriod_eq_complementaryRibbon {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) :
    actualHatPeriod s = ∑ i : Fin 8, ∫ t : ℝ in (0 : ℝ)..1,
      hatCutRoot s (complementaryTarget s e i t) * complementaryTargetP s e i t := by
  let B := hatCoordinate
  let T := complementaryTarget s e
  let BP := hatVelocity
  let TP := complementaryTargetP s e
  let U : Fin 8 → ℝ → ℝ → ℂ := fun i l p =>
    B i p + (contourWeight l : ℂ) * (T i p - B i p)
  let UP : Fin 8 → ℝ → ℝ → ℂ := fun i l p =>
    BP i + (contourWeight l : ℂ) * (TP i p - BP i)
  let UL : Fin 8 → ℝ → ℝ → ℂ := fun i l p =>
    (expandedWeightVelocity l : ℂ) * (T i p - B i p)
  let ULP : Fin 8 → ℝ → ℝ → ℂ := fun i l p =>
    (expandedWeightVelocity l : ℂ) * (TP i p - BP i)
  have hBc (i : Fin 8) : Continuous (B i) := hatCoordinate_continuous i
  have hTc (i : Fin 8) : Continuous (T i) :=
    continuous_iff_continuousAt.mpr fun p =>
      (complementaryTarget_hasDerivAt s e i p).continuousAt
  have hTPc (i : Fin 8) : Continuous (TP i) := by
    change Continuous (fun t => ((hatVelocity i).re : ℂ) *
      (1 + I * (((hatSegmentScale s).im / (hatSegmentScale s).re +
        (if complementaryUpper i then e else -e) * (-2 * (hatCoordinate i t).re) : ℝ) : ℂ)))
    fun_prop
  have hw : Continuous (fun v : ℝ × ℝ => (contourWeight v.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (contourWeight_differentiable.continuous.comp continuous_fst)
  have hwp : Continuous (fun v : ℝ × ℝ => (expandedWeightVelocity v.1 : ℂ)) := by
    unfold expandedWeightVelocity
    fun_prop
  have hUc (i : Fin 8) : Continuous (fun v : ℝ × ℝ => U i v.1 v.2) :=
    ((hBc i).comp continuous_snd).add (hw.mul
      (((hTc i).comp continuous_snd).sub ((hBc i).comp continuous_snd)))
  have hUPc (i : Fin 8) : Continuous (fun v : ℝ × ℝ => UP i v.1 v.2) :=
    continuous_const.add (hw.mul
      (((hTPc i).comp continuous_snd).sub continuous_const))
  have hULc (i : Fin 8) : Continuous (fun v : ℝ × ℝ => UL i v.1 v.2) := hwp.mul
    (((hTc i).comp continuous_snd).sub ((hBc i).comp continuous_snd))
  have hULPc (i : Fin 8) : Continuous (fun v : ℝ × ℝ => ULP i v.1 v.2) := hwp.mul
    (((hTPc i).comp continuous_snd).sub continuous_const)
  have hUa (i : Fin 8) (l p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      AnalyticAt ℂ (hatCutRoot s) (U i l p) :=
    complementaryRibbon_analytic hs he0 he i l hp
  have hL (i : Fin 8) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => U i y p) (UL i l p) l := by
    simpa only [U, UL] using ((expandedWeight_hasDerivAt l).ofReal_comp.mul_const
      (T i p - B i p)).const_add (B i p)
  have hP (i : Fin 8) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (U i l) (UP i l p) p :=
    (hatCoordinate_hasDerivAt i p).add
      (((complementaryTarget_hasDerivAt s e i p).sub
        (hatCoordinate_hasDerivAt i p)).const_mul (contourWeight l : ℂ))
  have hLP (i : Fin 8) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => UP i y p) (ULP i l p) l := by
    simpa only [UP, ULP] using ((expandedWeight_hasDerivAt l).ofReal_comp.mul_const
      (TP i p - BP i)).const_add (BP i)
  have hPL (i : Fin 8) (l p : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (UL i l) (ULP i l p) p :=
    ((complementaryTarget_hasDerivAt s e i p).sub
      (hatCoordinate_hasDerivAt i p)).const_mul (expandedWeightVelocity l : ℂ)
  have hc (l : ℝ) : ∑ i : Fin 8,
      (hatCutRoot s (U i l 1) * UL i l 1 - hatCutRoot s (U i l 0) * UL i l 0) = 0 := by
    have hj (i : Fin 7) : U i.castSucc l 1 = U i.succ l 0 ∧
        UL i.castSucc l 1 = UL i.succ l 0 := by
      have hB : B i.castSucc 1 = B i.succ 0 := by
        change hatCoordinate i.castSucc 1 = hatCoordinate i.succ 0
        rw [(hatCoordinate_endpoints _).2, (hatCoordinate_endpoints _).1]
        rfl
      simp only [U, UL, T, complementaryTarget_joins s e i, hB, and_self]
    have hclosed : U 7 l 1 = U 0 l 0 ∧ UL 7 l 1 = UL 0 l 0 := by
      have hB : B 7 1 = B 0 0 := by norm_num [B, hatCoordinate, hatVertex]
      simp only [U, UL, T, complementaryTarget_closed s e, hB, and_self]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero, add_zero]
    change
      (hatCutRoot s (U 0 l 1) * UL 0 l 1 - hatCutRoot s (U 0 l 0) * UL 0 l 0) +
      ((hatCutRoot s (U 1 l 1) * UL 1 l 1 - hatCutRoot s (U 1 l 0) * UL 1 l 0) +
      ((hatCutRoot s (U 2 l 1) * UL 2 l 1 - hatCutRoot s (U 2 l 0) * UL 2 l 0) +
      ((hatCutRoot s (U 3 l 1) * UL 3 l 1 - hatCutRoot s (U 3 l 0) * UL 3 l 0) +
      ((hatCutRoot s (U 4 l 1) * UL 4 l 1 - hatCutRoot s (U 4 l 0) * UL 4 l 0) +
      ((hatCutRoot s (U 5 l 1) * UL 5 l 1 - hatCutRoot s (U 5 l 0) * UL 5 l 0) +
      ((hatCutRoot s (U 6 l 1) * UL 6 l 1 - hatCutRoot s (U 6 l 0) * UL 6 l 0) +
       (hatCutRoot s (U 7 l 1) * UL 7 l 1 - hatCutRoot s (U 7 l 0) * UL 7 l 0))))))) = 0
    have h0 : U 0 l 1 = U 1 l 0 ∧ UL 0 l 1 = UL 1 l 0 := hj 0
    have h1 : U 1 l 1 = U 2 l 0 ∧ UL 1 l 1 = UL 2 l 0 := hj 1
    have h2 : U 2 l 1 = U 3 l 0 ∧ UL 2 l 1 = UL 3 l 0 := hj 2
    have h3 : U 3 l 1 = U 4 l 0 ∧ UL 3 l 1 = UL 4 l 0 := hj 3
    have h4 : U 4 l 1 = U 5 l 0 ∧ UL 4 l 1 = UL 5 l 0 := hj 4
    have h5 : U 5 l 1 = U 6 l 0 ∧ UL 5 l 1 = UL 6 l 0 := hj 5
    have h6 : U 6 l 1 = U 7 l 0 ∧ UL 6 l 1 = UL 7 l 0 := hj 6
    simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
      h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hclosed.1, hclosed.2]
    ring
  have hh := holomorphic_finite_variation hUc hUPc hULc hULPc hUa hL hP hLP hPL hc 0 1
  have hbase : actualHatPeriod s = ∑ i : Fin 8, ∫ p : ℝ in (0 : ℝ)..1,
      hatCutRoot s (B i p) * BP i := by
    unfold actualHatPeriod hatPiecePeriod
    apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    intro p hp
    have hp' : p ∈ Icc (0 : ℝ) 1 := by simpa using hp
    change hatRoot i s p * hatVelocity i = hatCutRoot s (hatCoordinate i p) * hatVelocity i
    have heq := hatCutRoot_on_piece hs i hp'
    change hatCutRoot s (hatCoordinate i p) = hatRoot i s p at heq
    rw [heq]
  rw [hbase]
  simpa only [U, UP, contourWeight_zero, contourWeight_one, ofReal_zero, ofReal_one,
    zero_mul, one_mul, add_zero, add_sub_cancel] using hh

lemma complementaryGraph_coverage (upper : Bool) {x : ℝ} (hx : x ∈ Icc (-6 : ℝ) 6) :
    ∃ (i : Fin 8) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      complementaryUpper i = upper ∧ (hatCoordinate i t).re = x := by
  cases upper
  · by_cases hl : x ≤ -1
    · refine ⟨7, (x + 6) / 5, ⟨by linarith [hx.1], by linarith⟩, by decide, ?_⟩
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    · by_cases hm : x ≤ 0
      · refine ⟨1, x + 1, ⟨by linarith, by linarith⟩, by decide, ?_⟩
        norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
      · refine ⟨2, x / 6, ⟨by linarith, by linarith [hx.2]⟩, by decide, ?_⟩
        norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
  · by_cases hm : x ≤ 0
    · refine ⟨5, -x / 6, ⟨by linarith, by linarith [hx.1]⟩, by decide, ?_⟩
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    · refine ⟨4, (6 - x) / 6, ⟨by linarith [hx.2], by linarith⟩, by decide, ?_⟩
      norm_num [hatCoordinate, hatVertex, mul_re, mul_im]

lemma complementaryGraph_analytic {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) (upper : Bool)
    {x : ℝ} (hx : x ∈ Icc (-6 : ℝ) 6) :
    AnalyticAt ℂ (hatCutRoot s) (complementaryGraph upper s e x) := by
  obtain ⟨i, t, ht, hi, hxi⟩ := complementaryGraph_coverage upper hx
  have hh := complementaryRibbon_analytic hs he0 he i 1 ht
  simpa only [complementaryRibbon, contourWeight_one, ofReal_one, one_mul,
    add_sub_cancel, complementaryTarget, hi, hxi] using hh

def complementaryForm (upper : Bool) (s : ℂ) (e x : ℝ) : ℂ :=
  hatCutRoot s (complementaryGraph upper s e x) * complementaryGraphP upper s e x

lemma complementaryForm_continuousOn {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) (upper : Bool) :
    ContinuousOn (complementaryForm upper s e) (Icc (-6 : ℝ) 6) := by
  have hG : Continuous (complementaryGraph upper s e) :=
    continuous_iff_continuousAt.mpr fun x =>
      (complementaryGraph_hasDerivAt upper s e x).continuousAt
  have hP : Continuous (complementaryGraphP upper s e) := by
    unfold complementaryGraphP
    fun_prop
  have hR : ContinuousOn (fun x => hatCutRoot s (complementaryGraph upper s e x))
      (Icc (-6 : ℝ) 6) := fun x hx =>
    ((complementaryGraph_analytic hs he0 he upper hx).continuousAt.comp
      hG.continuousAt).continuousWithinAt
  exact hR.mul hP.continuousOn

lemma complementaryForm_integrable {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) (upper : Bool)
    {a b : ℝ} (ha : a ∈ Icc (-6 : ℝ) 6) (hb : b ∈ Icc (-6 : ℝ) 6) :
    IntervalIntegrable (complementaryForm upper s e) volume a b :=
by
  apply ContinuousOn.intervalIntegrable
  apply (complementaryForm_continuousOn hs he0 he upper).mono
  intro x hx
  rw [mem_uIcc] at hx
  rcases hx with hx | hx
  · exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · exact ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩

lemma complementaryTarget_integral (s : ℂ) (e : ℝ) (i : Fin 8) :
    (∫ t : ℝ in (0 : ℝ)..1,
      hatCutRoot s (complementaryTarget s e i t) * complementaryTargetP s e i t) =
      ∫ x : ℝ in (hatVertex i.castSucc).re..(hatVertex i.succ).re,
        complementaryForm (complementaryUpper i) s e x := by
  let a := (hatVertex i.castSucc).re
  let d := (hatVelocity i).re
  have hx (t : ℝ) : (hatCoordinate i t).re = a + d * t := by
    simp only [hatCoordinate, add_re, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, hatVelocity, sub_re, a, d]
    ring
  have he : (hatVertex i.succ).re = a + d := by simp [a, d, hatVelocity]
  rw [he]
  calc
    _ = d • ∫ t : ℝ in (0 : ℝ)..1,
        complementaryForm (complementaryUpper i) s e (a + d * t) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t _
      change hatCutRoot s (complementaryGraph (complementaryUpper i) s e
        (hatCoordinate i t).re) *
        ((d : ℂ) * complementaryGraphP (complementaryUpper i) s e (hatCoordinate i t).re) =
          d • complementaryForm (complementaryUpper i) s e (a + d * t)
      rw [hx]
      simp only [complementaryForm, Complex.real_smul]
      ring
    _ = _ := by
      simpa only [mul_zero, mul_one, add_zero] using
        intervalIntegral.smul_integral_comp_add_mul
          (complementaryForm (complementaryUpper i) s e) d a (a := (0 : ℝ)) (b := 1)

/-- The eight original pieces reduce to the actual lower bank minus upper bank,
including the disappearing vertical pieces and both zero-bump changing-bank joins. -/
theorem actualHatPeriod_eq_complementaryBanks {s : ℂ} (hs : s ∈ note9FullDomain)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ complementaryEpsilon s) :
    actualHatPeriod s =
      (∫ x : ℝ in (-6 : ℝ)..6, complementaryForm false s e x) -
        ∫ x : ℝ in (-6 : ℝ)..6, complementaryForm true s e x := by
  rw [actualHatPeriod_eq_complementaryRibbon hs he0 he]
  simp_rw [complementaryTarget_integral]
  norm_num [Fin.sum_univ_succ, hatVertex, complementaryUpper]
  have hL := intervalIntegral.integral_add_adjacent_intervals
    (complementaryForm_integrable hs he0 he false (a := -6) (b := -1)
      (by norm_num) (by norm_num))
    (complementaryForm_integrable hs he0 he false (a := -1) (b := 0)
      (by norm_num) (by norm_num))
  have hL' := intervalIntegral.integral_add_adjacent_intervals
    (complementaryForm_integrable hs he0 he false (a := -6) (b := 0)
      (by norm_num) (by norm_num))
    (complementaryForm_integrable hs he0 he false (a := 0) (b := 6)
      (by norm_num) (by norm_num))
  have hU := intervalIntegral.integral_add_adjacent_intervals
    (complementaryForm_integrable hs he0 he true (a := 6) (b := 0)
      (by norm_num) (by norm_num))
    (complementaryForm_integrable hs he0 he true (a := 0) (b := -6)
      (by norm_num) (by norm_num))
  rw [show (∫ x : ℝ in (6 : ℝ)..-6, complementaryForm true s e x) =
    -(∫ x : ℝ in (-6 : ℝ)..6, complementaryForm true s e x) from
      intervalIntegral.integral_symm _ _] at hU
  linear_combination hL + hL' + hU

lemma hatSegment_ratio {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : 0 < t) :
    hatCutRatio s (hatSegmentPoint s t) = -((1 - t) / t : ℝ) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold hatCutRatio hatSegmentPoint
  have ha := hatSegmentScale_ne_zero hs
  push_cast
  field_simp [ha, ht']
  dsimp [hatSegmentScale]
  ring

lemma hatSegment_ratio_shift_im (s : ℂ) (t d : ℝ) :
    (hatCutRatio s (hatSegmentPoint s t + I * (d : ℂ))).im =
      (hatSegmentScale s).re * d /
        normSq (hatSegmentPoint s t + I * (d : ℂ) - nativeRoot2 s) := by
  rw [hatCutRatio, Complex.div_im, ← sub_div]
  congr 1
  simp only [hatSegmentPoint, hatSegmentScale, sub_re, sub_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, add_re, add_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add]
  ring

lemma hatSegment_shift_den_ne {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : 0 < t) (d : ℝ) :
    hatSegmentPoint s t + I * (d : ℂ) - nativeRoot2 s ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  have hp := mul_pos (hatSegmentScale_re_pos hs) ht
  simp only [hatSegmentPoint, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero,
    sub_zero, I_re, I_im, add_zero, zero_re, sub_re] at hh
  linarith

def hatBankSqrt (upper : Bool) (z : ℂ) : ℂ :=
  if upper then lowerUpperSqrtFormula z else lowerBankSqrt z
def hatBankShift (upper : Bool) (s : ℂ) (t d : ℝ) : ℂ :=
  hatSegmentPoint s t + I * ((if upper then d else -d : ℝ) : ℂ)
def hatBankRoot (upper : Bool) (s : ℂ) (t d : ℝ) : ℂ :=
  (hatBankShift upper s t d - nativeRoot2 s) *
    hatBankSqrt upper (hatCutRatio s (hatBankShift upper s t d)) *
    sqrt (hatBankShift upper s t d - nativeRoot1 s) / ((Real.sqrt 3 : ℝ) : ℂ)

lemma hatBankSqrt_continuous (upper : Bool) : Continuous (hatBankSqrt upper) := by
  cases upper
  · exact lowerBankSqrt_continuous
  · exact lowerUpperSqrtFormula_continuous
lemma hatBankShift_continuous (upper : Bool) (s : ℂ) (t : ℝ) :
    Continuous (hatBankShift upper s t) := by
  cases upper
  · change Continuous (fun d : ℝ => hatSegmentPoint s t + I * ((-d : ℝ) : ℂ))
    fun_prop
  · change Continuous (fun d : ℝ => hatSegmentPoint s t + I * (d : ℂ))
    fun_prop
lemma hatBankShift_zero (upper : Bool) (s : ℂ) (t : ℝ) :
    hatBankShift upper s t 0 = hatSegmentPoint s t := by
  cases upper <;> simp [hatBankShift]

lemma hatBankRoot_eq {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {d : ℝ} (hd : 0 < d) (upper : Bool) :
    hatBankRoot upper s t d = hatCutRoot s (hatBankShift upper s t d) := by
  have hsq (q : ℝ) : 0 < normSq (hatSegmentPoint s t + I * (q : ℂ) - nativeRoot2 s) :=
    normSq_pos.mpr (hatSegment_shift_den_ne hs ht.1 q)
  have he : sqrt (hatCutRatio s (hatBankShift upper s t d)) =
      hatBankSqrt upper (hatCutRatio s (hatBankShift upper s t d)) := by
    cases upper
    · apply sqrt_eq_lowerBank
      change (hatCutRatio s (hatSegmentPoint s t + I * ((-d : ℝ) : ℂ))).im < 0
      rw [hatSegment_ratio_shift_im]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (hatSegmentScale_re_pos hs) (neg_neg_of_pos hd)) (hsq (-d))
    · apply lowerSqrt_eq_upperFormula
      change 0 ≤ (hatCutRatio s (hatSegmentPoint s t + I * (d : ℂ))).im
      rw [hatSegment_ratio_shift_im]
      exact (div_pos (mul_pos (hatSegmentScale_re_pos hs) hd) (hsq d)).le
  unfold hatBankRoot hatCutRoot
  rw [he]

lemma hatBankRoot_continuousAt_zero {s : ℂ} (hs : 0 < s.im)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (upper : Bool) :
    ContinuousAt (hatBankRoot upper s t) 0 := by
  have hU := (hatBankShift_continuous upper s t).continuousAt (x := 0)
  have h2 : hatBankShift upper s t 0 - nativeRoot2 s ≠ 0 := by
    rw [hatBankShift_zero]
    simpa using hatSegment_shift_den_ne hs ht.1 0
  have hQ : ContinuousAt (fun d => hatCutRatio s (hatBankShift upper s t d)) 0 :=
    (hU.sub_const _).div (hU.sub_const _) h2
  have h1 : 0 < (hatBankShift upper s t 0 - nativeRoot1 s).re := by
    rw [hatBankShift_zero, sub_re]
    exact sub_pos.mpr (hatSegmentPoint_right_of_r1 hs ⟨ht.1.le, ht.2.le⟩)
  have hS := (Complex.differentiableAt_sqrt (Or.inl h1)).continuousAt.comp
    (f := fun d => hatBankShift upper s t d - nativeRoot1 s) (hU.sub_const _)
  exact (((hU.sub_const _).mul
    ((hatBankSqrt_continuous upper).continuousAt.comp hQ)).mul hS).div_const _

lemma hatBankRoot_zero {s : ℂ} (hs : 0 < s.im) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (upper : Bool) :
    hatBankRoot upper s t 0 = if upper then hatSegmentRoot s t else -hatSegmentRoot s t := by
  have hr : 0 ≤ (1 - t) / t := div_nonneg (by linarith [ht.2]) ht.1.le
  have hweight : (t : ℂ) * (Real.sqrt ((1 - t) / t) : ℂ) = (segmentWeight t : ℂ) := by
    rw [← ofReal_mul, segmentWeight_ratio_sqrt ht]
  have hsub : hatSegmentPoint s t - nativeRoot2 s = hatSegmentScale s * (t : ℂ) := by
    unfold hatSegmentPoint
    ring
  unfold hatBankRoot
  rw [hatBankShift_zero, hsub, hatSegment_ratio hs ht.1]
  cases upper
  · change hatSegmentScale s * (t : ℂ) * lowerBankSqrt (-((1 - t) / t : ℝ) : ℂ) *
        sqrt (hatSegmentPoint s t - nativeRoot1 s) / ((Real.sqrt 3 : ℝ) : ℂ) =
          -hatSegmentRoot s t
    rw [lowerBankSqrt_negative hr]
    calc
      _ = -(I / ((Real.sqrt 3 : ℝ) : ℂ) * hatSegmentScale s *
          ((t : ℂ) * (Real.sqrt ((1 - t) / t) : ℂ)) *
          sqrt (hatSegmentPoint s t - nativeRoot1 s)) := by ring
      _ = _ := by rw [hweight]; rfl
  · change hatSegmentScale s * (t : ℂ) *
        lowerUpperSqrtFormula (-((1 - t) / t : ℝ) : ℂ) *
        sqrt (hatSegmentPoint s t - nativeRoot1 s) / ((Real.sqrt 3 : ℝ) : ℂ) =
          hatSegmentRoot s t
    rw [upperBankSqrt_negative hr]
    calc
      _ = (I / ((Real.sqrt 3 : ℝ) : ℂ) * hatSegmentScale s *
          ((t : ℂ) * (Real.sqrt ((1 - t) / t) : ℂ)) *
          sqrt (hatSegmentPoint s t - nativeRoot1 s)) := by ring
      _ = _ := by rw [hweight]; rfl

lemma hatCutRoot_bank_tendsto {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (upper : Bool) :
    Tendsto (fun d => hatCutRoot s (hatBankShift upper s t d))
      (𝓝[>] (0 : ℝ)) (𝓝 (if upper then hatSegmentRoot s t else -hatSegmentRoot s t)) := by
  have hh : Tendsto (hatBankRoot upper s t) (𝓝[>] (0 : ℝ))
      (𝓝 (hatBankRoot upper s t 0)) :=
    (hatBankRoot_continuousAt_zero hs ht upper).tendsto.mono_left nhdsWithin_le_nhds
  rw [hatBankRoot_zero hs ht upper] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact hatBankRoot_eq hs ht hd upper

lemma hatCutRoot_square_all {s : ℂ} (hs : 0 < s.im) (u : ℂ) :
    hatCutRoot s u ^ 2 = nativeCubic u s := by
  by_cases he : u = nativeRoot2 s
  · subst u
    simp only [hatCutRoot, sub_self, zero_mul, zero_div, pow_two, mul_zero]
    exact (cardanoRoot_equation 1 hs).symm
  · exact hatCutRoot_square hs (sub_ne_zero.mpr he)

lemma hatCutRoot_norm_le {s : ℂ} (hs : 0 < s.im) (u : ℂ) :
    ‖hatCutRoot s u‖ ≤ 1 + ‖nativeCubic u s‖ := by
  have hh := congrArg norm (hatCutRoot_square_all hs u)
  rw [norm_pow] at hh
  nlinarith [norm_nonneg (hatCutRoot s u), norm_nonneg (nativeCubic u s)]

lemma complementaryForm_dominated {s : ℂ} (hs : s ∈ note9FullDomain) (upper : Bool) :
    ∃ C : ℝ, ∀ e : ℝ, 0 < e → e ≤ complementaryEpsilon s →
      ∀ x ∈ Icc (-6 : ℝ) 6, ‖complementaryForm upper s e x‖ ≤ C := by
  let M : ℝ × ℝ → ℝ := fun v =>
    (1 + ‖nativeCubic (complementaryGraph upper s v.1 v.2) s‖) *
      ‖complementaryGraphP upper s v.1 v.2‖
  have hc : Continuous M := by
    dsimp [M, complementaryGraph, complementaryGraphP, complementaryLine, complementaryBump,
      nativeCubic]
    split_ifs <;> fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (-6 : ℝ) 6))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, ?_⟩
  intro e he0 he x hx
  have he' : e ∈ Icc (0 : ℝ) 1 :=
    ⟨he0.le, he.trans ((min_le_left _ _).trans (by norm_num))⟩
  have hh := hC (e, x) ⟨he', hx⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (by positivity : 0 ≤ 1 + ‖nativeCubic (complementaryGraph upper s e x) s‖)
    (norm_nonneg _))] at hh
  exact (show ‖complementaryForm upper s e x‖ ≤ M (e, x) by
    rw [complementaryForm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hatCutRoot_norm_le hs.1 _) (norm_nonneg _)).trans hh

def complementaryDifference (s : ℂ) (e x : ℝ) : ℂ :=
  complementaryForm false s e x - complementaryForm true s e x

def complementaryDifferenceLimit (s : ℂ) (x : ℝ) : ℂ :=
  if x ∈ Ioo (nativeRoot2 s).re (nativeRoot3 s).re then
    -2 * hatSegmentRoot s ((x - (nativeRoot2 s).re) / (hatSegmentScale s).re) *
      complementaryGraphP true s 0 x else 0

lemma complementaryDifference_dominated {s : ℂ} (hs : s ∈ note9FullDomain) :
    ∃ C : ℝ, ∀ e : ℝ, 0 < e → e ≤ complementaryEpsilon s →
      ∀ x ∈ Icc (-6 : ℝ) 6, ‖complementaryDifference s e x‖ ≤ C := by
  obtain ⟨A, hA⟩ := complementaryForm_dominated hs false
  obtain ⟨B, hB⟩ := complementaryForm_dominated hs true
  refine ⟨A + B, ?_⟩
  intro e he0 he x hx
  exact (norm_sub_le _ _).trans (add_le_add (hA e he0 he x hx) (hB e he0 he x hx))

lemma complementaryGraph_zero (upper : Bool) (s : ℂ) (x : ℝ) :
    complementaryGraph upper s 0 x = (x : ℂ) + I * (complementaryLine s x : ℂ) := by
  cases upper <;> simp [complementaryGraph]
lemma complementaryGraphP_zero (upper : Bool) (s : ℂ) (x : ℝ) :
    complementaryGraphP upper s 0 x =
      1 + I * (((hatSegmentScale s).im / (hatSegmentScale s).re : ℝ) : ℂ) := by
  cases upper <;> simp [complementaryGraphP]
lemma complementaryGraph_parameter_continuous (upper : Bool) (s : ℂ) (x : ℝ) :
    Continuous (fun e => complementaryGraph upper s e x) := by
  unfold complementaryGraph
  split_ifs <;> fun_prop
lemma complementaryGraphP_parameter_continuous (upper : Bool) (s : ℂ) (x : ℝ) :
    Continuous (fun e => complementaryGraphP upper s e x) := by
  unfold complementaryGraphP
  split_ifs <;> fun_prop

lemma complementaryGraph_zero_off_cut {s : ℂ} (hs : 0 < s.im) {x : ℝ}
    (hx : x ∉ Icc (nativeRoot2 s).re (nativeRoot3 s).re) :
    complementaryGraph true s 0 x ∈ hatCutDomain s := by
  constructor
  · rintro ⟨t, ht, he⟩
    have hh := congrArg Complex.re he
    rw [complementaryGraph_zero] at hh
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] at hh
    apply hx
    rw [← hh, hatSegmentPoint_re]
    have hr := actual_roots_re_order hs
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [complementaryGraph_zero]
    by_cases hr : (nativeRoot1 s).re < x
    · left
      simpa using sub_pos.mpr hr
    · right
      have hx' : x ≤ 0 := by linarith [(nativeRoots_locations hs).2.1]
      have hg := complementaryLine_pos_of_nonpos hs hx'
      have hi : 0 < ((x : ℂ) + I * (complementaryLine s x : ℂ) - nativeRoot1 s).im := by
        simp only [sub_im, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
          zero_mul, one_mul, zero_add]
        linarith [(nativeRoots_locations hs).1]
      exact hi.ne'

lemma complementaryGraph_as_bank {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (_ht : t ∈ Ioo (0 : ℝ) 1) (upper : Bool) (e : ℝ) :
    complementaryGraph upper s e (hatSegmentPoint s t).re =
      hatBankShift upper s t (e * complementaryBump (hatSegmentPoint s t).re) := by
  have hg := complementaryLine_on_segment hs t
  apply Complex.ext
  · cases upper <;> simp [complementaryGraph, hatBankShift]
  · cases upper <;> simp [complementaryGraph, hatBankShift, hg]

lemma complementaryDifference_inside_tendsto {s : ℂ} (hs : s ∈ note9FullDomain)
    {x : ℝ} (hx : x ∈ Ioo (nativeRoot2 s).re (nativeRoot3 s).re) :
    Tendsto (fun e => complementaryDifference s e x) (𝓝[>] (0 : ℝ))
      (𝓝 (complementaryDifferenceLimit s x)) := by
  let t := (x - (nativeRoot2 s).re) / (hatSegmentScale s).re
  have hr := hatSegmentScale_re_pos hs.1
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    dsimp [t]
    refine ⟨div_pos (sub_pos.mpr hx.1) hr, ?_⟩
    rw [div_lt_one hr]
    simpa only [hatSegmentScale, sub_re] using sub_lt_sub_right hx.2 (nativeRoot2 s).re
  have he : (hatSegmentPoint s t).re = x := by
    rw [hatSegmentPoint_re]
    dsimp [t]
    field_simp [hr.ne']
    simp only [hatSegmentScale, sub_re]
    ring
  have hb : 0 < complementaryBump x := by
    rw [← he]
    exact complementaryBump_on_segment hs ⟨ht.1.le, ht.2.le⟩
  have hd : Tendsto (fun e : ℝ => e * complementaryBump x)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun e : ℝ => e * complementaryBump x) 0 := by fun_prop
      simpa only [zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he'
      exact mul_pos he' hb
  have hbank (upper : Bool) : Tendsto
      (fun e => hatCutRoot s (complementaryGraph upper s e x)) (𝓝[>] (0 : ℝ))
      (𝓝 (if upper then hatSegmentRoot s t else -hatSegmentRoot s t)) := by
    have hh := (hatCutRoot_bank_tendsto hs.1 ht upper).comp hd
    simpa only [Function.comp_def, ← he, complementaryGraph_as_bank hs.1 ht] using hh
  have hp (upper : Bool) : Tendsto (fun e => complementaryGraphP upper s e x)
      (𝓝[>] (0 : ℝ)) (𝓝 (complementaryGraphP upper s 0 x)) :=
    (complementaryGraphP_parameter_continuous upper s x).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hh := ((hbank false).mul (hp false)).sub ((hbank true).mul (hp true))
  have heq : complementaryDifferenceLimit s x =
      (-hatSegmentRoot s t) * complementaryGraphP false s 0 x -
        hatSegmentRoot s t * complementaryGraphP true s 0 x := by
    rw [complementaryDifferenceLimit, ite_eq_left hx, complementaryGraphP_zero,
      complementaryGraphP_zero]
    dsimp only [t]
    ring
  rw [heq]
  exact hh

lemma complementaryDifference_outside_tendsto {s : ℂ} (hs : 0 < s.im) {x : ℝ}
    (hx : x ∉ Icc (nativeRoot2 s).re (nativeRoot3 s).re) :
    Tendsto (fun e => complementaryDifference s e x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hc := (hatCutRoot_analytic (complementaryGraph_zero_off_cut hs hx)).continuousAt
  have hbank (upper : Bool) : Tendsto
      (fun e => hatCutRoot s (complementaryGraph upper s e x)) (𝓝[>] (0 : ℝ))
      (𝓝 (hatCutRoot s (complementaryGraph true s 0 x))) := by
    have hg : Tendsto (fun e => complementaryGraph upper s e x) (𝓝[>] (0 : ℝ))
        (𝓝 (complementaryGraph true s 0 x)) := by
      simpa only [complementaryGraph_zero] using
        ((complementaryGraph_parameter_continuous upper s x).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp hg
  have hp (upper : Bool) : Tendsto (fun e => complementaryGraphP upper s e x)
      (𝓝[>] (0 : ℝ)) (𝓝 (complementaryGraphP upper s 0 x)) :=
    (complementaryGraphP_parameter_continuous upper s x).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hh := ((hbank false).mul (hp false)).sub ((hbank true).mul (hp true))
  simpa only [complementaryDifference, complementaryForm, complementaryGraphP_zero,
    sub_self] using hh

lemma complementaryDifference_integral_tendsto {s : ℂ} (hs : s ∈ note9FullDomain) :
    Tendsto (fun e => ∫ x : ℝ in (-6 : ℝ)..6, complementaryDifference s e x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ in (-6 : ℝ)..6, complementaryDifferenceLimit s x)) := by
  obtain ⟨C, hC⟩ := complementaryDifference_dominated hs
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e ∧ e ≤ complementaryEpsilon s := by
    have hh : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), e < complementaryEpsilon s :=
      eventually_lt_nhds (complementaryEpsilon_pos hs.1)
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with e he he'
    exact ⟨he, he'.le⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
  · filter_upwards [hevent] with e he
    exact ((complementaryForm_integrable hs he.1 he.2 false (by norm_num) (by norm_num)).sub
      (complementaryForm_integrable hs he.1 he.2 true
        (by norm_num) (by norm_num))).def'.aestronglyMeasurable
  · filter_upwards [hevent] with e he
    exact Filter.Eventually.of_forall fun x hx => hC e he.1 he.2 x (by
      simpa only [uIcc_of_le (by norm_num : (-6 : ℝ) ≤ 6)] using uIoc_subset_uIcc hx)
  · exact intervalIntegrable_const
  · filter_upwards [Measure.ae_ne volume (nativeRoot2 s).re,
      Measure.ae_ne volume (nativeRoot3 s).re] with x h2 h3
    intro _hx
    by_cases hx : x ∈ Ioo (nativeRoot2 s).re (nativeRoot3 s).re
    · exact complementaryDifference_inside_tendsto hs hx
    · have hn : x ∉ Icc (nativeRoot2 s).re (nativeRoot3 s).re := by
        intro hh
        exact hx ⟨lt_of_le_of_ne hh.1 (Ne.symm h2), lt_of_le_of_ne hh.2 h3⟩
      simpa only [complementaryDifferenceLimit, ite_eq_right hx] using
        complementaryDifference_outside_tendsto hs.1 hn

lemma complementaryGraphP_zero_eq {s : ℂ} (hs : 0 < s.im) (upper : Bool) (x : ℝ) :
    complementaryGraphP upper s 0 x =
      hatSegmentScale s / ((hatSegmentScale s).re : ℂ) := by
  rw [complementaryGraphP_zero]
  have hr := hatSegmentScale_re_pos hs
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, hr.ne']

lemma complementaryDifferenceLimit_integral {s : ℂ} (hs : s ∈ note9FullDomain) :
    (∫ x : ℝ in (-6 : ℝ)..6, complementaryDifferenceLimit s x) =
      hatSegmentPeriod s := by
  let F : ℝ → ℂ := fun x =>
    -2 * hatSegmentRoot s ((x - (nativeRoot2 s).re) / (hatSegmentScale s).re) *
      complementaryGraphP true s 0 x
  have hsub : Ioo (nativeRoot2 s).re (nativeRoot3 s).re ⊆ Ioc (-6 : ℝ) 6 := by
    intro x hx
    have h2 := abs_le.mp ((abs_re_le_norm (nativeRoot2 s)).trans (original_roots_norm hs).2.1.le)
    have h3 := abs_le.mp ((abs_re_le_norm (nativeRoot3 s)).trans (original_roots_norm hs).2.2.le)
    constructor <;> linarith [hx.1, hx.2]
  have he : complementaryDifferenceLimit s =
      (Ioo (nativeRoot2 s).re (nativeRoot3 s).re).indicator F := by
    funext x
    by_cases hx : x ∈ Ioo (nativeRoot2 s).re (nativeRoot3 s).re <;>
      simp [complementaryDifferenceLimit, Set.indicator, F, hx]
  rw [he, intervalIntegral.integral_of_le (by norm_num : (-6 : ℝ) ≤ 6),
    MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (actual_roots_re_order hs.1).2.le]
  have ha := hatSegmentScale_re_pos hs.1
  have hr : (nativeRoot3 s).re = (nativeRoot2 s).re + (hatSegmentScale s).re := by
    simp [hatSegmentScale]
  rw [hr, ← show (hatSegmentScale s).re •
      (∫ t : ℝ in (0 : ℝ)..1, F ((nativeRoot2 s).re + (hatSegmentScale s).re * t)) =
      ∫ x : ℝ in (nativeRoot2 s).re..(nativeRoot2 s).re + (hatSegmentScale s).re, F x from by
        simpa only [mul_zero, mul_one, add_zero] using
          intervalIntegral.smul_integral_comp_add_mul F (hatSegmentScale s).re
            (nativeRoot2 s).re (a := (0 : ℝ)) (b := 1)]
  rw [← intervalIntegral.integral_smul, hatSegmentPeriod, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _ht
  have ht : ((nativeRoot2 s).re + (hatSegmentScale s).re * t - (nativeRoot2 s).re) /
      (hatSegmentScale s).re = t := by field_simp [ha.ne']; ring
  simp only [F, ht, complementaryGraphP_zero_eq hs.1, Complex.real_smul]
  have hc : ((hatSegmentScale s).re : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  field_simp [hc]

/-- The original eight-piece complementary period, not a chosen PF solution,
is exactly its calibrated r₂-to-r₃ cut expression. -/
theorem actualHatPeriod_eq_hatSegment {s : ℂ} (hs : s ∈ note9FullDomain) :
    actualHatPeriod s = hatSegmentPeriod s := by
  have hh := complementaryDifference_integral_tendsto hs
  rw [complementaryDifferenceLimit_integral hs] at hh
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x : ℝ in (-6 : ℝ)..6, complementaryDifference s e x) = actualHatPeriod s := by
    have hg : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), e < complementaryEpsilon s :=
      eventually_lt_nhds (complementaryEpsilon_pos hs.1)
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono nhdsWithin_le_nhds] with e he he'
    change (∫ x : ℝ in (-6 : ℝ)..6,
      complementaryForm false s e x - complementaryForm true s e x) = actualHatPeriod s
    rw [intervalIntegral.integral_sub
      (complementaryForm_integrable hs he he'.le false (by norm_num) (by norm_num))
      (complementaryForm_integrable hs he he'.le true (by norm_num) (by norm_num))]
    exact (actualHatPeriod_eq_complementaryBanks hs he he'.le).symm
  have hc : Tendsto (fun e => ∫ x : ℝ in (-6 : ℝ)..6, complementaryDifference s e x)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualHatPeriod s)) :=
    tendsto_const_nhds.congr' (hevent.mono fun e he => he.symm)
  exact tendsto_nhds_unique hc hh

/-- Its sign is fixed by the first-quadrant square root of i, not a period value. -/
def triangleKappa : ℂ := (1 + I) / ((Real.sqrt 2 : ℝ) : ℂ)
lemma triangleKappa_re_pos : 0 < triangleKappa.re := by
  simp only [triangleKappa, div_ofReal_re, add_re, one_re, I_re, add_zero]
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
lemma triangleKappa_im_eq_re : triangleKappa.im = triangleKappa.re := by
  simp [triangleKappa, div_ofReal_re, div_ofReal_im]
lemma triangleKappa_square : triangleKappa ^ 2 = I := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [triangleKappa, div_pow, h2]
  linear_combination (1 / 2 : ℂ) * I_sq
lemma triangleKappa_star : triangleKappa = I * star triangleKappa := by
  apply Complex.ext <;> simp [triangleKappa, div_ofReal_re, div_ofReal_im, Complex.mul_re,
    Complex.mul_im]
  ring

lemma sqrt_mul_real_nonneg {a : ℂ} (ha : 0 < a.re) {r : ℝ} (hr : 0 ≤ r) :
    sqrt (a * (r : ℂ)) = sqrt a * (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp
  · have hh : (((Real.sqrt r : ℝ) : ℂ)) ^ 2 = (r : ℂ) := by
      norm_cast
      exact Real.sq_sqrt hr.le
    apply eq_of_square_of_re_pos
    · rw [lowerSqrt_square, mul_pow, lowerSqrt_square, hh]
    · apply lowerSqrt_re_pos_of_re_pos
      simpa using mul_pos ha hr
    · simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using
        mul_pos (lowerSqrt_re_pos_of_re_pos ha) (Real.sqrt_pos.mpr hr)

lemma sqrt_I_mul_of_im_neg {a : ℂ} (ha : a.im < 0) :
    sqrt (I * a) = triangleKappa * sqrt a := by
  apply eq_of_square_of_re_pos
  · rw [lowerSqrt_square, mul_pow, triangleKappa_square, lowerSqrt_square]
  · apply lowerSqrt_re_pos_of_re_pos
    simpa using neg_pos.mpr ha
  · simp only [mul_re, triangleKappa_im_eq_re]
    nlinarith [mul_pos triangleKappa_re_pos (sqrt_re_pos_of_im_ne ha.ne),
      mul_neg_of_pos_of_neg triangleKappa_re_pos (sqrt_im_neg_of_im_neg ha)]

def triangleStrip (s : ℂ) : Set ℂ :=
  {u | (nativeRoot1 s).re < u.re ∧ u.re < (nativeRoot3 s).re ∧ u.im < (nativeRoot2 s).im}
def triangleClosedStrip (s : ℂ) : Set ℂ :=
  {u | (nativeRoot1 s).re ≤ u.re ∧ u.re ≤ (nativeRoot3 s).re ∧ u.im ≤ (nativeRoot2 s).im}
def triangleSheet (s u : ℂ) : ℂ :=
  triangleKappa / ((Real.sqrt 3 : ℝ) : ℂ) *
    sqrt (u - nativeRoot1 s) * sqrt (I * (u - nativeRoot2 s)) * sqrt (nativeRoot3 s - u)

def triangleVertex (s : ℂ) : Fin 4 → ℂ :=
  ![nativeRoot1 s, nativeRoot2 s, nativeRoot3 s, nativeRoot1 s]
def triangleCoordinate (s : ℂ) (i : Fin 3) (t : ℝ) : ℂ :=
  triangleVertex s i.castSucc + (t : ℂ) *
    (triangleVertex s i.succ - triangleVertex s i.castSucc)
def triangleVelocity (s : ℂ) (i : Fin 3) : ℂ :=
  triangleVertex s i.succ - triangleVertex s i.castSucc

lemma triangleSheet_square {s : ℂ} (hs : 0 < s.im) (u : ℂ) :
    triangleSheet s u ^ 2 = nativeCubic u s := by
  have h3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [triangleSheet, mul_pow, mul_pow, mul_pow, div_pow, triangleKappa_square, h3,
    lowerSqrt_square, lowerSqrt_square, lowerSqrt_square, nativeCubic_factor s u hs]
  linear_combination -(1 / 3 : ℂ) * (u - nativeRoot1 s) * (u - nativeRoot2 s) *
    (u - nativeRoot3 s) * I_sq

lemma triangleSheet_analytic {s u : ℂ} (hu : u ∈ triangleStrip s) :
    AnalyticAt ℂ (triangleSheet s) u := by
  have h1 : 0 < (u - nativeRoot1 s).re := by simpa using sub_pos.mpr hu.1
  have h2 : 0 < (I * (u - nativeRoot2 s)).re := by
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_im]
    linarith [hu.2.2]
  have h3 : 0 < (nativeRoot3 s - u).re := by simpa using sub_pos.mpr hu.2.1
  have hS (f : ℂ → ℂ) (hf : AnalyticAt ℂ f u) (hr : 0 < (f u).re) :
      AnalyticAt ℂ (fun z => sqrt (f z)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (Or.inl hr)).comp hf
  have hA : AnalyticAt ℂ (fun v => sqrt (v - nativeRoot1 s)) u :=
    hS _ (analyticAt_id.sub analyticAt_const) h1
  have hB : AnalyticAt ℂ (fun v => sqrt (I * (v - nativeRoot2 s))) u :=
    hS _ (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)) h2
  have hC : AnalyticAt ℂ (fun v => sqrt (nativeRoot3 s - v)) u :=
    hS _ (analyticAt_const.sub analyticAt_id) h3
  exact ((analyticAt_const.mul hA).mul hB).mul hC

lemma triangleSheet_continuousAt {s u : ℂ} (hu : u ∈ triangleClosedStrip s) :
    ContinuousAt (triangleSheet s) u := by
  have h1 : 0 ≤ (u - nativeRoot1 s).re := by simpa using sub_nonneg.mpr hu.1
  have h2 : 0 ≤ (I * (u - nativeRoot2 s)).re := by
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_im]
    linarith [hu.2.2]
  have h3 : 0 ≤ (nativeRoot3 s - u).re := by simpa using sub_nonneg.mpr hu.2.1
  have hA : ContinuousAt (fun v : ℂ => sqrt (v - nativeRoot1 s)) u :=
    (Complex.continuousAt_sqrt (Or.inl h1)).comp
      (f := fun v : ℂ => v - nativeRoot1 s) (continuousAt_id.sub continuousAt_const)
  have hB : ContinuousAt (fun v : ℂ => sqrt (I * (v - nativeRoot2 s))) u :=
    (Complex.continuousAt_sqrt (Or.inl h2)).comp
      (f := fun v : ℂ => I * (v - nativeRoot2 s))
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
  have hC : ContinuousAt (fun v : ℂ => sqrt (nativeRoot3 s - v)) u :=
    (Complex.continuousAt_sqrt (Or.inl h3)).comp
      (f := fun v : ℂ => nativeRoot3 s - v) (continuousAt_const.sub continuousAt_id)
  exact ((hA.const_mul _).mul hB).mul hC

lemma triangleCoordinate_bounds {s : ℂ} (hs : 0 < s.im) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : triangleCoordinate s i t ∈ triangleClosedStrip s := by
  have hr := actual_roots_re_order hs
  have hl := nativeRoots_locations hs
  fin_cases i <;> norm_num [triangleCoordinate, triangleVertex, triangleClosedStrip,
    mul_re, mul_im] <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

lemma triangle_scaled_mem {s u : ℂ} (hs : 0 < s.im) (hu : u ∈ triangleClosedStrip s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : (r : ℂ) * u ∈ triangleStrip s := by
  have hl := nativeRoots_locations hs
  have h1 : (nativeRoot1 s).re < 0 := by linarith [hl.2.1]
  simp only [triangleStrip, mem_ofPred_eq, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hu.1)]
  · nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hu.2.1)]
  · nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hu.2.2)]

lemma triangleCoordinate_hasDerivAt (s : ℂ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (triangleCoordinate s i) (triangleVelocity s i) t := by
  convert (((hasDerivAt_id t).ofReal_comp).mul_const
    (triangleVertex s i.succ - triangleVertex s i.castSucc)).const_add
      (triangleVertex s i.castSucc) using 1 <;> first | rfl | simp [triangleVelocity]

lemma triangleCoordinate_endpoints (s : ℂ) (i : Fin 3) :
    triangleCoordinate s i 0 = triangleVertex s i.castSucc ∧
      triangleCoordinate s i 1 = triangleVertex s i.succ := by
  simp [triangleCoordinate]

lemma triangleCoordinate_joins (s : ℂ) (i : Fin 2) :
    triangleCoordinate s i.castSucc 1 = triangleCoordinate s i.succ 0 := by
  rw [(triangleCoordinate_endpoints _ _).2, (triangleCoordinate_endpoints _ _).1]
  rfl
lemma triangleCoordinate_closed (s : ℂ) :
    triangleCoordinate s 2 1 = triangleCoordinate s 0 0 := by
  norm_num [triangleCoordinate, triangleVertex]

lemma triangle_shrunken_period_zero {s : ℂ} (hs : 0 < s.im) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑ i : Fin 3, ∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s ((r : ℂ) * triangleCoordinate s i t) *
        ((r : ℂ) * triangleVelocity s i)) = 0 := by
  let U : Fin 3 → ℝ → ℝ → ℂ := fun i l t =>
    (r : ℂ) * (contourWeight l : ℂ) * triangleCoordinate s i t
  let UP : Fin 3 → ℝ → ℝ → ℂ := fun i l _t =>
    (r : ℂ) * (contourWeight l : ℂ) * triangleVelocity s i
  let UL : Fin 3 → ℝ → ℝ → ℂ := fun i l t =>
    (r : ℂ) * (expandedWeightVelocity l : ℂ) * triangleCoordinate s i t
  let ULP : Fin 3 → ℝ → ℝ → ℂ := fun i l _t =>
    (r : ℂ) * (expandedWeightVelocity l : ℂ) * triangleVelocity s i
  have hC (i : Fin 3) : Continuous (triangleCoordinate s i) :=
    continuous_iff_continuousAt.mpr fun t => (triangleCoordinate_hasDerivAt s i t).continuousAt
  have hw : Continuous (fun v : ℝ × ℝ => (contourWeight v.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (contourWeight_differentiable.continuous.comp continuous_fst)
  have hwp : Continuous (fun v : ℝ × ℝ => (expandedWeightVelocity v.1 : ℂ)) := by
    unfold expandedWeightVelocity
    fun_prop
  have hU (i : Fin 3) : Continuous (fun v : ℝ × ℝ => U i v.1 v.2) :=
    (continuous_const.mul hw).mul ((hC i).comp continuous_snd)
  have hUP (i : Fin 3) : Continuous (fun v : ℝ × ℝ => UP i v.1 v.2) :=
    (continuous_const.mul hw).mul continuous_const
  have hUL (i : Fin 3) : Continuous (fun v : ℝ × ℝ => UL i v.1 v.2) :=
    (continuous_const.mul hwp).mul ((hC i).comp continuous_snd)
  have hULP (i : Fin 3) : Continuous (fun v : ℝ × ℝ => ULP i v.1 v.2) :=
    (continuous_const.mul hwp).mul continuous_const
  have hR (i : Fin 3) (l t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AnalyticAt ℂ (triangleSheet s) (U i l t) := by
    have hw0 := contourWeight_mem l
    have hscale0 := mul_nonneg hr0 hw0.1
    have hscale1 : r * contourWeight l < 1 :=
      (mul_le_of_le_one_right hr0 hw0.2).trans_lt hr1
    have hh := triangle_scaled_mem hs (triangleCoordinate_bounds hs i ht) hscale0 hscale1
    exact triangleSheet_analytic (by simpa only [U, ofReal_mul] using hh)
  have hL (i : Fin 3) (l t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => U i y t) (UL i l t) l := by
    exact (((expandedWeight_hasDerivAt l).ofReal_comp.const_mul (r : ℂ)).mul_const
      (triangleCoordinate s i t))
  have hP (i : Fin 3) (l t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (U i l) (UP i l t) t :=
    (triangleCoordinate_hasDerivAt s i t).const_mul ((r : ℂ) * (contourWeight l : ℂ))
  have hLP (i : Fin 3) (l t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => UP i y t) (ULP i l t) l :=
    (((expandedWeight_hasDerivAt l).ofReal_comp.const_mul (r : ℂ)).mul_const
      (triangleVelocity s i))
  have hPL (i : Fin 3) (l t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (UL i l) (ULP i l t) t :=
    (triangleCoordinate_hasDerivAt s i t).const_mul
      ((r : ℂ) * (expandedWeightVelocity l : ℂ))
  have hc (l : ℝ) : ∑ i : Fin 3,
      (triangleSheet s (U i l 1) * UL i l 1 - triangleSheet s (U i l 0) * UL i l 0) = 0 := by
    have h0 : U 0 l 1 = U 1 l 0 ∧ UL 0 l 1 = UL 1 l 0 := by
      have he : triangleCoordinate s 0 1 = triangleCoordinate s 1 0 :=
        triangleCoordinate_joins s 0
      simp only [U, UL, he, and_self]
    have h1 : U 1 l 1 = U 2 l 0 ∧ UL 1 l 1 = UL 2 l 0 := by
      have he : triangleCoordinate s 1 1 = triangleCoordinate s 2 0 :=
        triangleCoordinate_joins s 1
      simp only [U, UL, he, and_self]
    have h2 : U 2 l 1 = U 0 l 0 ∧ UL 2 l 1 = UL 0 l 0 := by
      simp only [U, UL, triangleCoordinate_closed, and_self]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero, add_zero]
    change (triangleSheet s (U 0 l 1) * UL 0 l 1 -
        triangleSheet s (U 0 l 0) * UL 0 l 0) +
      ((triangleSheet s (U 1 l 1) * UL 1 l 1 -
        triangleSheet s (U 1 l 0) * UL 1 l 0) +
       (triangleSheet s (U 2 l 1) * UL 2 l 1 -
        triangleSheet s (U 2 l 0) * UL 2 l 0)) = 0
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    ring
  have hh := holomorphic_finite_variation hU hUP hUL hULP hR hL hP hLP hPL hc 0 1
  simpa only [U, UP, contourWeight_zero, contourWeight_one, ofReal_zero, ofReal_one,
    mul_zero, mul_one, zero_mul, intervalIntegral.integral_zero,
    Finset.sum_const_zero] using hh.symm

lemma triangle_scaled_mem_closed {s u : ℂ} (hs : 0 < s.im)
    (hu : u ∈ triangleClosedStrip s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (r : ℂ) * u ∈ triangleClosedStrip s := by
  rcases hr.2.eq_or_lt with he | he
  · subst r
    simpa using hu
  · have hh := triangle_scaled_mem hs hu hr.1 he
    exact ⟨hh.1.le, hh.2.1.le, hh.2.2.le⟩

def triangleForm (s : ℂ) (i : Fin 3) (r t : ℝ) : ℂ :=
  triangleSheet s ((r : ℂ) * triangleCoordinate s i t) * ((r : ℂ) * triangleVelocity s i)

lemma triangleForm_continuousOn {s : ℂ} (hs : 0 < s.im) (i : Fin 3) :
    ContinuousOn (fun v : ℝ × ℝ => triangleForm s i v.1 v.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hC : Continuous (triangleCoordinate s i) :=
    continuous_iff_continuousAt.mpr fun t => (triangleCoordinate_hasDerivAt s i t).continuousAt
  have hU : Continuous (fun v : ℝ × ℝ => (v.1 : ℂ) * triangleCoordinate s i v.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (hC.comp continuous_snd)
  have hV : Continuous (fun v : ℝ × ℝ => (v.1 : ℂ) * triangleVelocity s i) := by fun_prop
  have hR : ContinuousOn (fun v : ℝ × ℝ =>
      triangleSheet s ((v.1 : ℂ) * triangleCoordinate s i v.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun v hv =>
    ((triangleSheet_continuousAt
      (triangle_scaled_mem_closed hs (triangleCoordinate_bounds hs i hv.2) hv.1)).comp
        (f := fun v : ℝ × ℝ => (v.1 : ℂ) * triangleCoordinate s i v.2)
        hU.continuousAt).continuousWithinAt
  exact hR.mul hV.continuousOn

lemma triangleForm_integral_tendsto {s : ℂ} (hs : 0 < s.im) (i : Fin 3) :
    Tendsto (fun r => ∫ t : ℝ in (0 : ℝ)..1, triangleForm s i r t)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ t : ℝ in (0 : ℝ)..1, triangleForm s i 1 t)) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      (triangleForm_continuousOn hs i)
  have hevent : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Icc (0 : ℝ) 1 := by
    have hh : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < r := eventually_gt_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with r hr hr'
    exact ⟨hr'.le, hr.le⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
  · filter_upwards [hevent] with r hr
    have hc : ContinuousOn (triangleForm s i r) (Icc (0 : ℝ) 1) := by
      intro t ht
      have hh := triangleForm_continuousOn hs i (r, t) ⟨hr, ht⟩
      exact hh.comp (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun u hu => ⟨hr, hu⟩)
    exact (hc.intervalIntegrable_of_Icc (by norm_num)).def'.aestronglyMeasurable
  · filter_upwards [hevent] with r hr
    exact Filter.Eventually.of_forall fun t ht => hC (r, t) ⟨hr, by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    have hR := triangleSheet_continuousAt (triangleCoordinate_bounds hs i ht')
    have hU : Tendsto (fun r : ℝ => (r : ℂ) * triangleCoordinate s i t)
        (𝓝[<] (1 : ℝ)) (𝓝 (triangleCoordinate s i t)) := by
      simpa only [ofReal_one, one_mul] using
        (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mul_const
          (triangleCoordinate s i t) |>.mono_left nhdsWithin_le_nhds
    have hV : Tendsto (fun r : ℝ => (r : ℂ) * triangleVelocity s i)
        (𝓝[<] (1 : ℝ)) (𝓝 (triangleVelocity s i)) := by
      simpa only [ofReal_one, one_mul] using
        (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mul_const
          (triangleVelocity s i) |>.mono_left nhdsWithin_le_nhds
    simpa only [triangleForm, ofReal_one, one_mul, Function.comp_def] using
      (hR.tendsto.comp hU).mul hV

/-- Actual triangle addition on the original calibrated algebraic curve.
Shrinking gives zero before any endpoint limit, and the caps are included by continuity. -/
theorem triangle_period_zero {s : ℂ} (hs : 0 < s.im) :
    (∑ i : Fin 3, ∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s i t) * triangleVelocity s i) = 0 := by
  have hh := tendsto_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => triangleForm_integral_tendsto hs i)
  have hevent : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      (∑ i : Fin 3, ∫ t : ℝ in (0 : ℝ)..1, triangleForm s i r t) = 0 := by
    have hg : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < r := eventually_gt_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono nhdsWithin_le_nhds] with r hr hr'
    exact triangle_shrunken_period_zero hs hr'.le hr
  have hc : Tendsto (fun r => ∑ i : Fin 3,
      ∫ t : ℝ in (0 : ℝ)..1, triangleForm s i r t) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (hevent.mono fun r hr => hr.symm)
  have heq := tendsto_nhds_unique hh hc
  simpa only [triangleForm, ofReal_one, one_mul] using heq

lemma triangleSheet_on_hatSegment {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleSheet s (hatSegmentPoint s t) = hatSegmentRoot s t := by
  have ha := hatSegmentScale_re_pos hs
  have hi := hatSegmentScale_im_neg hs
  have hsub : I * (hatSegmentPoint s t - nativeRoot2 s) =
      (I * hatSegmentScale s) * (t : ℂ) := by
    unfold hatSegmentPoint
    ring
  have hsub' : nativeRoot3 s - hatSegmentPoint s t =
      hatSegmentScale s * ((1 - t : ℝ) : ℂ) := by
    unfold hatSegmentPoint hatSegmentScale
    push_cast
    ring
  have hIa : 0 < (I * hatSegmentScale s).re := by simpa using neg_pos.mpr hi
  have hq : (Real.sqrt t : ℂ) * (Real.sqrt (1 - t) : ℂ) = (segmentWeight t : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul ht.1]
    rfl
  rw [triangleSheet, hsub, hsub', sqrt_mul_real_nonneg hIa ht.1,
    sqrt_mul_real_nonneg ha (sub_nonneg.mpr ht.2), sqrt_I_mul_of_im_neg hi]
  calc
    _ = triangleKappa ^ 2 / ((Real.sqrt 3 : ℝ) : ℂ) *
        (sqrt (hatSegmentScale s)) ^ 2 *
        ((Real.sqrt t : ℂ) * (Real.sqrt (1 - t) : ℂ)) *
        sqrt (hatSegmentPoint s t - nativeRoot1 s) := by ring
    _ = _ := by rw [triangleKappa_square, lowerSqrt_square, hq]; rfl

lemma triangleSheet_on_rootSegment {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleSheet s (rootSegmentPoint s t) = -rootSegmentRoot s t := by
  have ha : 0 < (segmentScale s).re := lt_trans (by norm_num) (segmentScale_re hs)
  have hi : (rootSegmentPoint s t - nativeRoot2 s).im < 0 := by
    rw [sub_im]
    linarith [rootSegmentPoint_im_neg hs ht, (nativeRoots_locations hs).2.2.1]
  have hsub : rootSegmentPoint s t - nativeRoot1 s =
      segmentScale s * ((1 - t : ℝ) : ℂ) := by
    unfold rootSegmentPoint segmentScale
    push_cast
    ring
  have hsub' : nativeRoot3 s - rootSegmentPoint s t = segmentScale s * (t : ℂ) := by
    unfold rootSegmentPoint
    ring
  have hq : (Real.sqrt (1 - t) : ℂ) * (Real.sqrt t : ℂ) = (segmentWeight t : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (sub_nonneg.mpr ht.2)]
    unfold segmentWeight
    congr 2
    ring
  rw [triangleSheet, hsub, hsub', sqrt_mul_real_nonneg ha (sub_nonneg.mpr ht.2),
    sqrt_mul_real_nonneg ha ht.1, sqrt_I_mul_of_im_neg hi]
  calc
    _ = triangleKappa ^ 2 / ((Real.sqrt 3 : ℝ) : ℂ) * (sqrt (segmentScale s)) ^ 2 *
        ((Real.sqrt (1 - t) : ℂ) * (Real.sqrt t : ℂ)) *
        sqrt (rootSegmentPoint s t - nativeRoot2 s) := by ring
    _ = _ := by
      rw [triangleKappa_square, lowerSqrt_square, hq, segment_last_sqrt_product hs ht]
      unfold rootSegmentRoot
      ring

lemma triangleSheet_static_reflection {s u : ℂ} (hs : 0 < s.im)
    (hu : u ∈ triangleStrip s) :
    triangleSheet (periodReflection s) (-2 - star u) = I * star (triangleSheet s u) := by
  have h1 : 0 < (u - nativeRoot1 s).re := by simpa using sub_pos.mpr hu.1
  have h2 : 0 < (I * (u - nativeRoot2 s)).re := by
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_im]
    linarith [hu.2.2]
  have h3 : 0 < (nativeRoot3 s - u).re := by simpa using sub_pos.mpr hu.2.1
  have he1 : -2 - star u - nativeRoot1 (periodReflection s) =
      star (nativeRoot3 s - u) := by rw [reflected_root1 hs]; simp
  have he2 : I * (-2 - star u - nativeRoot2 (periodReflection s)) =
      star (I * (u - nativeRoot2 s)) := by
    rw [reflected_root2 hs]
    simp
    ring
  have he3 : nativeRoot3 (periodReflection s) - (-2 - star u) =
      star (u - nativeRoot1 s) := by rw [reflected_root3 hs]; simp
  rw [triangleSheet, he1, he2, he3, sqrt_star_of_re_pos h3,
    sqrt_star_of_re_pos h2, sqrt_star_of_re_pos h1]
  simp only [triangleSheet, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
  conv_lhs => rw [triangleKappa_star]
  simp only [Complex.star_def]
  ring

lemma triangleCoordinate_second (s : ℂ) (t : ℝ) :
    triangleCoordinate s 1 t = hatSegmentPoint s t := by
  norm_num [triangleCoordinate, triangleVertex, hatSegmentPoint, hatSegmentScale]
  ring
lemma triangleCoordinate_third (s : ℂ) (t : ℝ) :
    triangleCoordinate s 2 t = rootSegmentPoint s t := by
  norm_num [triangleCoordinate, triangleVertex, rootSegmentPoint, segmentScale]
  ring
lemma triangleVelocity_second (s : ℂ) : triangleVelocity s 1 = hatSegmentScale s := by
  norm_num [triangleVelocity, triangleVertex, hatSegmentScale]
lemma triangleVelocity_third (s : ℂ) : triangleVelocity s 2 = -segmentScale s := by
  norm_num [triangleVelocity, triangleVertex, segmentScale]
lemma triangleCoordinate_first_reflected {s : ℂ} (hs : 0 < s.im) (t : ℝ) :
    triangleCoordinate (periodReflection s) 0 t = -2 - star (hatSegmentPoint s (1 - t)) := by
  norm_num [triangleCoordinate, triangleVertex]
  rw [reflected_root1 hs, reflected_root2 hs]
  simp [hatSegmentPoint, hatSegmentScale]
  ring
lemma triangleVelocity_first_reflected {s : ℂ} (hs : 0 < s.im) :
    triangleVelocity (periodReflection s) 0 = star (hatSegmentScale s) := by
  norm_num [triangleVelocity, triangleVertex]
  rw [reflected_root1 hs, reflected_root2 hs]
  simp [hatSegmentScale]

lemma hatSegmentPoint_mem_strip {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : hatSegmentPoint s t ∈ triangleStrip s := by
  refine ⟨hatSegmentPoint_right_of_r1 hs ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
  · rw [hatSegmentPoint_re]
    nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr (actual_roots_re_order hs).2)]
  · rw [hatSegmentPoint_im]
    have hl := nativeRoots_locations hs
    nlinarith [mul_pos ht.1 (show 0 < (nativeRoot2 s).im - (nativeRoot3 s).im by
      linarith [hl.2.2.1, hl.2.2.2.1])]

lemma triangle_first_reflected_period {s : ℂ} (hs : 0 < s.im) :
    (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet (periodReflection s) (triangleCoordinate (periodReflection s) 0 t) *
        triangleVelocity (periodReflection s) 0) =
      -I / 2 * star (hatSegmentPeriod s) := by
  have hh : (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet (periodReflection s) (triangleCoordinate (periodReflection s) 0 t) *
        triangleVelocity (periodReflection s) 0) =
      ∫ t : ℝ in (0 : ℝ)..1,
        I * star (hatSegmentRoot s (1 - t)) * star (hatSegmentScale s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1
    intro ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hv : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    rw [triangleCoordinate_first_reflected hs, triangleSheet_static_reflection hs
      (hatSegmentPoint_mem_strip hs hv), triangleSheet_on_hatSegment hs ⟨hv.1.le, hv.2.le⟩,
      triangleVelocity_first_reflected hs]
  rw [hh]
  have he := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => star (hatSegmentRoot s t)) (a := (0 : ℝ)) (b := 1) 1
  have he' : (∫ t : ℝ in (0 : ℝ)..1, star (hatSegmentRoot s (1 - t))) =
      star (∫ t : ℝ in (0 : ℝ)..1, hatSegmentRoot s t) := by
    rw [show (∫ t : ℝ in (0 : ℝ)..1, star (hatSegmentRoot s (1 - t))) =
      ∫ t : ℝ in (0 : ℝ)..1, star (hatSegmentRoot s t) from by
        simpa only [sub_self, sub_zero] using he]
    exact intervalIntegral.intervalIntegral_conj
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, he']
  simp only [hatSegmentPeriod, star_mul, star_ofNat, star_neg, Complex.star_def]
  ring

lemma triangle_second_period {s : ℂ} (hs : 0 < s.im) :
    (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1) =
      -(hatSegmentPeriod s) / 2 := by
  have he : (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1) =
      (∫ t : ℝ in (0 : ℝ)..1, hatSegmentRoot s t) * hatSegmentScale s := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    change triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1 =
      hatSegmentRoot s t * hatSegmentScale s
    rw [triangleCoordinate_second, triangleVelocity_second,
      triangleSheet_on_hatSegment hs (by simpa using ht)]
  rw [he, hatSegmentPeriod]
  ring

lemma triangle_third_period {s : ℂ} (hs : 0 < s.im) :
    (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 2 t) * triangleVelocity s 2) =
      rootSegmentPeriod s / 2 := by
  have he : (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 2 t) * triangleVelocity s 2) =
      (∫ t : ℝ in (0 : ℝ)..1, rootSegmentRoot s t) * segmentScale s := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    change triangleSheet s (triangleCoordinate s 2 t) * triangleVelocity s 2 =
      rootSegmentRoot s t * segmentScale s
    rw [triangleCoordinate_third, triangleVelocity_third,
      triangleSheet_on_rootSegment hs (by simpa using ht)]
    ring
  rw [he, rootSegmentPeriod_eq_integralRoot]
  ring

/-- Genuine calibrated cycle addition. Both periods remain their original
contour integrals; the actual triangle is the producer of the addition identity. -/
theorem originalHat_static_reflection {s : ℂ} (hs : s ∈ reflectionLens) :
    actualHatPeriod s - positiveNote9Period s =
      -I * star (actualHatPeriod (periodReflection s)) := by
  have hΦ : 0 < (periodReflection s).im := by
    rw [periodReflection_im]
    exact hs.1.1
  have hh := triangle_period_zero hs.1.1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
  simp only [Fin.sum_univ_zero, add_zero] at hh
  change (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 0 t) * triangleVelocity s 0) +
    ((∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1) +
     (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 2 t) * triangleVelocity s 2)) = 0 at hh
  have hfirst := triangle_first_reflected_period hΦ
  rw [periodReflection_involution] at hfirst
  rw [hfirst, triangle_second_period hs.1.1, triangle_third_period hs.1.1,
    ← actualHatPeriod_eq_hatSegment hs.1, ← actualHatPeriod_eq_hatSegment hs.2,
    ← originalJ_eq_rootSegment hs.1] at hh
  linear_combination -(2 : ℂ) * hh

end WP.Analysis.PainleveSchwarzMiddle
