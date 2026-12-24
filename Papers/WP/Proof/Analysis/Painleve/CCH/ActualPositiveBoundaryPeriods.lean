import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalSchwarzLocalGeometry

/-! Incoming upper values on the positive real parameter ray. The lower Cardano
logarithm is retained; the raw total real Cardano values are not substituted. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveUnboundedSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods
open scoped Topology

def positiveMagnitude (x : ℝ) : ℝ := -middleA x + Real.sqrt (middleA x ^ 2 - 1)
def positiveQ (x : ℝ) : ℂ := -(positiveMagnitude x : ℂ)
def positiveLog (x : ℝ) : ℂ := (Real.log (positiveMagnitude x) : ℂ) - (Real.pi : ℂ) * I
def positiveZ (x : ℝ) : ℂ := exp (positiveLog x / 3)
def positiveW (k : Fin 3) (x : ℝ) : ℂ := cardanoOmega ^ k.val * positiveZ x
def positiveRoot (k : Fin 3) (x : ℝ) : ℂ := -1 + positiveW k x + (positiveW k x)⁻¹

theorem positiveMagnitude_gt_one {x : ℝ} (hx : 0 < x) : 1 < positiveMagnitude x := by
  have ha : middleA x < -1 := by dsimp [middleA]; linarith
  have hh := Real.sqrt_nonneg (middleA x ^ 2 - 1)
  dsimp [positiveMagnitude]
  linarith

lemma positiveQ_neg {x : ℝ} (hx : 0 < x) : (positiveQ x).re < 0 := by
  simpa [positiveQ] using neg_neg_of_pos (lt_trans zero_lt_one (positiveMagnitude_gt_one hx))

lemma positiveW_ne_zero (k : Fin 3) (x : ℝ) : positiveW k x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ cardanoOmega_ne_zero) (exp_ne_zero _)

lemma positiveQ_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto cardanoQ (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveQ x)) := by
  have ha : middleA x < -1 := by dsimp [middleA]; linarith
  have h1 := (cardanoA_upper_trace x).sub_const (1 : ℂ)
  have h2 := (cardanoA_upper_trace x).add_const (1 : ℂ)
  have hbank (a : ℂ → ℂ) {b : ℂ}
      (hb : Tendsto a (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 b))
      (hi : ∀ s : ℂ, 0 < s.im → (a s).im < 0) :
      Tendsto (fun s => sqrt (a s)) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
        (𝓝 (lowerBankSqrt b)) := by
    apply (lowerBankSqrt_continuous.continuousAt.tendsto.comp hb).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (sqrt_eq_lowerBank (hi s hs)).symm
  have hs1 := hbank _ h1 (fun s hs => by simpa using cardanoA_im hs)
  have hs2 := hbank _ h2 (fun s hs => by simpa using cardanoA_im hs)
  have hv1 : lowerBankSqrt ((middleA x : ℂ) - 1) =
      -(Real.sqrt (1 - middleA x) : ℂ) * I := by
    rw [show (middleA x : ℂ) - 1 = -((1 - middleA x : ℝ) : ℂ) by push_cast; ring]
    exact lowerBankSqrt_negative (by linarith)
  have hv2 : lowerBankSqrt ((middleA x : ℂ) + 1) =
      -(Real.sqrt (-1 - middleA x) : ℂ) * I := by
    rw [show (middleA x : ℂ) + 1 = -((-1 - middleA x : ℝ) : ℂ) by push_cast; ring]
    exact lowerBankSqrt_negative (by linarith)
  have hmul : Real.sqrt (1 - middleA x) * Real.sqrt (-1 - middleA x) =
      Real.sqrt (middleA x ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    ring
  have he : (middleA x : ℂ) + lowerBankSqrt ((middleA x : ℂ) - 1) *
      lowerBankSqrt ((middleA x : ℂ) + 1) = positiveQ x := by
    rw [hv1, hv2]
    have hh := congrArg (fun r : ℝ => (r : ℂ)) hmul
    push_cast at hh
    unfold positiveQ positiveMagnitude
    push_cast
    linear_combination -hh +
      (Real.sqrt (1 - middleA x) : ℂ) * (Real.sqrt (-1 - middleA x) : ℂ) * I_sq
  rw [← he]
  exact (cardanoA_upper_trace x).add (hs1.mul hs2)

lemma positiveLog_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s => log (cardanoQ s)) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (positiveLog x)) := by
  have hQ : Tendsto cardanoQ (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝[{z : ℂ | z.im < 0}] (positiveQ x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨positiveQ_upper_trace hx, by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact cardanoQ_im hs⟩
  have hh := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (positiveQ_neg hx) (by simp [positiveQ])).comp hQ
  simpa [positiveLog, positiveQ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans zero_lt_one (positiveMagnitude_gt_one hx)), Function.comp_def] using hh

/-- These are the actual incoming roots, including the lower logarithm at Q<0. -/
theorem positiveRoot_upper_trace (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    Tendsto (cardanoRoot k) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (positiveRoot k x)) := by
  have hZ := Complex.continuous_exp.continuousAt.tendsto.comp
    ((positiveLog_upper_trace hx).div_const (3 : ℂ))
  have hW : Tendsto (cardanoW k) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (positiveW k x)) := tendsto_const_nhds.mul hZ
  exact (tendsto_const_nhds.add hW).add (hW.inv₀ (positiveW_ne_zero k x))

def positiveRadius (x : ℝ) : ℝ := Real.exp (Real.log (positiveMagnitude x) / 3)

lemma positiveRadius_gt_one {x : ℝ} (hx : 0 < x) : 1 < positiveRadius x := by
  apply Real.one_lt_exp_iff.mpr
  exact div_pos (Real.log_pos (positiveMagnitude_gt_one hx)) (by norm_num)

lemma positiveW_exp (k : Fin 3) (x : ℝ) :
    positiveW k x = exp (positiveLog x / 3 + (2 * Real.pi * I / 3) * k.val) := by
  rw [positiveW, cardanoOmega, positiveZ, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

lemma positiveW_zero (x : ℝ) :
    positiveW 0 x = (positiveRadius x : ℂ) *
      ((1 / 2 : ℂ) - I * (Real.sqrt 3 : ℂ) / 2) := by
  rw [positiveW_exp]
  have hc : Real.cos (-Real.pi / 3) = (1 / 2 : ℝ) := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_three]
  have hs : Real.sin (-Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_three, neg_div]
  apply Complex.ext <;>
    simp [positiveLog, positiveRadius, exp_re, exp_im, mul_re, mul_im, hc, hs]
  ring

lemma positiveW_one (x : ℝ) :
    positiveW 1 x = (positiveRadius x : ℂ) *
      ((1 / 2 : ℂ) + I * (Real.sqrt 3 : ℂ) / 2) := by
  rw [positiveW_exp]
  have he : positiveLog x / 3 + (2 * Real.pi * I / 3) * (1 : Fin 3).val =
      (Real.log (positiveMagnitude x) / 3 : ℂ) + ((Real.pi / 3 : ℝ) : ℂ) * I := by
    simp [positiveLog]
    ring
  rw [he]
  apply Complex.ext <;> simp [positiveRadius, exp_re, exp_im, mul_re, mul_im,
    Real.cos_pi_div_three, Real.sin_pi_div_three]

lemma positiveW_two (x : ℝ) : positiveW 2 x = -(positiveRadius x : ℂ) := by
  rw [positiveW_exp]
  have he : positiveLog x / 3 + (2 * Real.pi * I / 3) * (2 : Fin 3).val =
      (Real.log (positiveMagnitude x) / 3 : ℂ) + (Real.pi : ℂ) * I := by
    simp [positiveLog]
    ring
  rw [he]
  apply Complex.ext <;> simp [positiveRadius, exp_re, exp_im]

lemma positiveRoot1_im_zero (x : ℝ) : (positiveRoot 2 x).im = 0 := by
  simp [positiveRoot, positiveW_two]

lemma positiveRoots_conjugate (x : ℝ) : positiveRoot 1 x = star (positiveRoot 0 x) := by
  rw [positiveRoot, positiveRoot, positiveW_one, positiveW_zero]
  simp only [map_add, map_neg, map_one, map_inv₀, map_mul, map_sub, map_div₀,
    map_ofNat, star_def, conj_ofReal, conj_I]
  ring

lemma positiveW_norm (k : Fin 3) (x : ℝ) : ‖positiveW k x‖ = positiveRadius x := by
  have hO : ‖cardanoOmega‖ = 1 := by simp [cardanoOmega, norm_exp, mul_re]
  simp [positiveW, positiveZ, positiveLog, norm_pow, hO, norm_exp, positiveRadius]

lemma positiveRadius_pos (x : ℝ) : 0 < positiveRadius x := Real.exp_pos _

lemma positiveRadius_sum {x : ℝ} (hx : 0 < x) :
    2 < positiveRadius x + (positiveRadius x)⁻¹ ∧
      0 < positiveRadius x - (positiveRadius x)⁻¹ := by
  have hr := positiveRadius_gt_one hx
  have hp := positiveRadius_pos x
  have hi := inv_pos.mpr hp
  have hm := mul_inv_cancel₀ hp.ne'
  have his : (positiveRadius x)⁻¹ < 1 := (inv_lt_one₀ hp).mpr hr
  constructor
  · have hh := sq_pos_of_pos (sub_pos.mpr hr)
    nlinarith
  · linarith

lemma positiveRoot1_re (x : ℝ) :
    (positiveRoot 2 x).re = -1 - positiveRadius x - (positiveRadius x)⁻¹ := by
  simp [positiveRoot, positiveW_two]
  ring

lemma positiveRoot3_re (x : ℝ) :
    (positiveRoot 0 x).re = -1 + (positiveRadius x + (positiveRadius x)⁻¹) / 2 := by
  rw [positiveRoot, add_re, add_re, neg_re, one_re, Complex.inv_re,
    normSq_eq_norm_sq, positiveW_norm]
  rw [positiveW_zero]
  norm_num [mul_re, mul_im]
  field_simp [(positiveRadius_pos x).ne']
  ring

lemma positiveRoot3_im (x : ℝ) :
    (positiveRoot 0 x).im = -(Real.sqrt 3 / 2) *
      (positiveRadius x - (positiveRadius x)⁻¹) := by
  rw [positiveRoot, add_im, add_im, neg_im, one_im, Complex.inv_im,
    normSq_eq_norm_sq, positiveW_norm]
  rw [positiveW_zero]
  norm_num [mul_re, mul_im]
  field_simp [(positiveRadius_pos x).ne']
  ring

lemma positiveRoot_locations {x : ℝ} (hx : 0 < x) :
    (positiveRoot 2 x).re < -3 ∧ (positiveRoot 2 x).im = 0 ∧
      0 < (positiveRoot 0 x).re ∧ (positiveRoot 0 x).im < 0 ∧
      positiveRoot 1 x = star (positiveRoot 0 x) := by
  have hr := positiveRadius_sum hx
  refine ⟨?_, positiveRoot1_im_zero x, ?_, ?_, positiveRoots_conjugate x⟩
  · rw [positiveRoot1_re]
    linarith [hr.1]
  · rw [positiveRoot3_re]
    linarith [hr.1]
  · rw [positiveRoot3_im]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)) hr.2


/-- A continuous auxiliary projection; equality with the actual radical is
always supplied on the relevant right half plane before it is used. -/
def rightProjection (z : ℂ) : ℂ := (max z.re 0 : ℝ) + (z.im : ℂ) * I
def rightSqrt (z : ℂ) : ℂ := sqrt (rightProjection z)

lemma rightProjection_re (z : ℂ) : (rightProjection z).re = max z.re 0 := by
  simp [rightProjection]
lemma rightProjection_eq {z : ℂ} (hz : 0 ≤ z.re) : rightProjection z = z := by
  apply Complex.ext <;> simp [rightProjection, max_eq_left hz]
lemma rightSqrt_eq {z : ℂ} (hz : 0 ≤ z.re) : rightSqrt z = sqrt z := by
  rw [rightSqrt, rightProjection_eq hz]
@[fun_prop] lemma rightSqrt_continuous : Continuous rightSqrt := by
  have hp : Continuous rightProjection := by unfold rightProjection; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (Complex.continuousAt_sqrt (Or.inl (by rw [rightProjection_re]; positivity))).comp
    hp.continuousAt

def lowerKernelIntegral (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, (segmentWeight t : ℂ) * lowerBankSqrt (z - (t : ℂ))
def rightKernelIntegral (v : ℂ × ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, (segmentWeight t : ℂ) * rightSqrt (v.1 + v.2 * (t : ℂ))

lemma lowerKernelIntegral_continuous : Continuous lowerKernelIntegral := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((Complex.continuous_ofReal.comp (segmentWeight_continuous.comp continuous_snd)).mul
    (lowerBankSqrt_continuous.comp
      (continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd))))
lemma rightKernelIntegral_continuous : Continuous rightKernelIntegral := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (Complex.continuous_ofReal.comp (segmentWeight_continuous.comp continuous_snd)).mul
    (rightSqrt_continuous.comp
      ((continuous_fst.fst).add (continuous_fst.snd.mul
        (Complex.continuous_ofReal.comp continuous_snd))))

lemma actualJ_auxiliary_kernel {s : ℂ} (hs : 0 < s.im) :
    globalOriginalJ s = (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      segmentScale s ^ 2 * sqrt (segmentScale s) * lowerKernelIntegral (segmentZeta s) := by
  rw [globalOriginalJ_normalized]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t _ht
  rw [globalNormalizedKernel, globalRadicand, ite_eq_right Bool.false_ne_true]
  rw [sqrt_eq_lowerBank (by simpa using segmentZeta_im_neg hs)]

lemma actualHat_auxiliary_kernel {s : ℂ} (hs : 0 < s.im) :
    globalOriginalHat s = (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      hatSegmentScale s ^ 2 *
        rightKernelIntegral (nativeRoot2 s - nativeRoot1 s, hatSegmentScale s) := by
  rw [globalOriginalHat_normalized]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  rw [globalNormalizedKernel, globalRadicand, ite_eq_left rfl]
  dsimp [rightKernelIntegral]
  have hr : 0 ≤ (nativeRoot2 s - nativeRoot1 s + hatSegmentScale s * (t : ℂ)).re := by
    have hh := hatSegmentPoint_right_of_r1 hs ht'
    simp only [hatSegmentPoint, add_re, sub_re] at hh ⊢
    linarith
  rw [rightSqrt_eq hr]
  congr 2
  unfold hatSegmentPoint
  ring

def positiveScale31 (x : ℝ) : ℂ := positiveRoot 0 x - positiveRoot 2 x
def positiveScale23 (x : ℝ) : ℂ := positiveRoot 0 x - positiveRoot 1 x
def positiveZeta (x : ℝ) : ℂ :=
  (positiveRoot 0 x - positiveRoot 1 x) / (positiveRoot 0 x - positiveRoot 2 x)
def positiveJ (x : ℝ) : ℂ := (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
  positiveScale31 x ^ 2 * sqrt (positiveScale31 x) * lowerKernelIntegral (positiveZeta x)
def positiveHat (x : ℝ) : ℂ := (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
  positiveScale23 x ^ 2 *
    rightKernelIntegral (positiveRoot 1 x - positiveRoot 2 x, positiveScale23 x)

lemma positiveScale31_re_pos {x : ℝ} (hx : 0 < x) : 0 < (positiveScale31 x).re := by
  have hh := positiveRoot_locations hx
  simp only [positiveScale31, sub_re]
  linarith [hh.1, hh.2.2.1]
lemma positiveScale31_ne_zero {x : ℝ} (hx : 0 < x) : positiveScale31 x ≠ 0 := by
  intro he
  have hh := positiveScale31_re_pos hx
  simp [he] at hh

lemma positiveScale31_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto segmentScale (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveScale31 x)) :=
  (positiveRoot_upper_trace 0 hx).sub (positiveRoot_upper_trace 2 hx)
lemma positiveScale23_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto hatSegmentScale (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveScale23 x)) :=
  (positiveRoot_upper_trace 0 hx).sub (positiveRoot_upper_trace 1 hx)
lemma positiveZeta_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto segmentZeta (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveZeta x)) := by
  have hh := (positiveScale23_upper_trace hx).div (positiveScale31_upper_trace hx)
    (positiveScale31_ne_zero hx)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (segmentZeta_formula hs).symm

/-- Full upper-domain traces of the same globally constructed integral periods. -/
theorem positiveJ_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto globalOriginalJ (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveJ x)) := by
  have ha := positiveScale31_upper_trace hx
  have hi := lowerKernelIntegral_continuous.continuousAt.tendsto.comp
    (positiveZeta_upper_trace hx)
  have hs := (Complex.continuousAt_sqrt (Or.inl (positiveScale31_re_pos hx).le)).tendsto.comp ha
  apply (((tendsto_const_nhds.mul (ha.pow 2)).mul hs).mul hi).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (actualJ_auxiliary_kernel hs).symm

theorem positiveHat_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto globalOriginalHat (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveHat x)) := by
  have ha := positiveScale23_upper_trace hx
  have hr := (positiveRoot_upper_trace 1 hx).sub (positiveRoot_upper_trace 2 hx)
  have hi := rightKernelIntegral_continuous.continuousAt.tendsto.comp (hr.prodMk_nhds ha)
  apply ((tendsto_const_nhds.mul (ha.pow 2)).mul hi).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (actualHat_auxiliary_kernel hs).symm


/-- A globally continuous auxiliary form. On the actual closed root triangle all
three projections are identities, so this is exactly the original sheet. -/
def rootTriangleVertex (v : Fin 3 → ℂ) : Fin 4 → ℂ := ![v 2, v 1, v 0, v 2]
def rootTrianglePoint (v : Fin 3 → ℂ) (i : Fin 3) (t : ℝ) : ℂ :=
  rootTriangleVertex v i.castSucc +
    (t : ℂ) * (rootTriangleVertex v i.succ - rootTriangleVertex v i.castSucc)
def rootTriangleVelocity (v : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  rootTriangleVertex v i.succ - rootTriangleVertex v i.castSucc
def rootTriangleSheet (v : Fin 3 → ℂ) (u : ℂ) : ℂ :=
  triangleKappa / ((Real.sqrt 3 : ℝ) : ℂ) * rightSqrt (u - v 2) *
    rightSqrt (I * (u - v 1)) * rightSqrt (v 0 - u)
def rootTrianglePeriod (v : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1,
    rootTriangleSheet v (rootTrianglePoint v i t) * rootTriangleVelocity v i

@[fun_prop] lemma rootTriangleVertex_continuous (i : Fin 4) :
    Continuous (fun v : Fin 3 → ℂ => rootTriangleVertex v i) := by
  fin_cases i
  · exact continuous_apply 2
  · exact continuous_apply 1
  · exact continuous_apply 0
  · exact continuous_apply 2

lemma rootTrianglePeriod_continuous (i : Fin 3) :
    Continuous (fun v : Fin 3 → ℂ => rootTrianglePeriod v i) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold rootTriangleSheet rootTrianglePoint rootTriangleVelocity
  fun_prop

lemma actual_triangle_auxiliary {s : ℂ} (hs : 0 < s.im) (i : Fin 3) :
    rootTrianglePeriod (fun k => cardanoRoot k s) i =
      ∫ t : ℝ in (0 : ℝ)..1,
        triangleSheet s (triangleCoordinate s i t) * triangleVelocity s i := by
  apply intervalIntegral.integral_congr
  intro t ht
  have hb := triangleCoordinate_bounds hs i (by simpa using ht)
  change triangleKappa / ((Real.sqrt 3 : ℝ) : ℂ) *
      rightSqrt (triangleCoordinate s i t - nativeRoot1 s) *
      rightSqrt (I * (triangleCoordinate s i t - nativeRoot2 s)) *
      rightSqrt (nativeRoot3 s - triangleCoordinate s i t) * triangleVelocity s i = _
  rw [rightSqrt_eq (by simpa only [sub_re] using sub_nonneg.mpr hb.1),
    rightSqrt_eq (by simpa [mul_re] using sub_nonneg.mpr hb.2.2),
    rightSqrt_eq (by simpa only [sub_re] using sub_nonneg.mpr hb.2.1)]
  rfl

lemma rootTrianglePeriod_upper_trace (i : Fin 3) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s => ∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s i t) * triangleVelocity s i)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (rootTrianglePeriod (fun k => positiveRoot k x) i)) := by
  have hr : Tendsto (fun s k => cardanoRoot k s)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (fun k => positiveRoot k x)) :=
    tendsto_pi_nhds.mpr (fun k => positiveRoot_upper_trace k hx)
  apply ((rootTrianglePeriod_continuous i).continuousAt.tendsto.comp hr).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact actual_triangle_auxiliary hs i

lemma positiveTriangle_period_zero {x : ℝ} (hx : 0 < x) :
    ∑ i : Fin 3, rootTrianglePeriod (fun k => positiveRoot k x) i = 0 := by
  have := upper_real_neBot x
  have hh := tendsto_finsetSum Finset.univ (fun i _ => rootTrianglePeriod_upper_trace i hx)
  have hz : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (∑ i : Fin 3, rootTrianglePeriod (fun k => positiveRoot k x) i)) := by
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact triangle_period_zero hs
  exact tendsto_nhds_unique hz tendsto_const_nhds

lemma positiveTriangle_third {x : ℝ} (hx : 0 < x) :
    rootTrianglePeriod (fun k => positiveRoot k x) 2 = positiveJ x / 2 := by
  have := upper_real_neBot x
  apply tendsto_nhds_unique (rootTrianglePeriod_upper_trace 2 hx)
  apply ((positiveJ_upper_trace hx).div_const (2 : ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (triangle_third_period hs).symm

lemma positiveTriangle_second {x : ℝ} (hx : 0 < x) :
    rootTrianglePeriod (fun k => positiveRoot k x) 1 = -(positiveHat x) / 2 := by
  have := upper_real_neBot x
  apply tendsto_nhds_unique (rootTrianglePeriod_upper_trace 1 hx)
  apply (((positiveHat_upper_trace hx).neg).div_const (2 : ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (triangle_second_period hs).symm

lemma sqrt_star_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : sqrt (star z) = star (sqrt z) := by
  have ha : arg z ≠ Real.pi := by
    have hh := (arg_le_pi_div_two_iff.mpr (Or.inl hz))
    linarith [Real.pi_pos]
  simpa only [Complex.sqrt, Complex.star_def, map_inv₀, map_ofNat] using
    Complex.conj_cpow z (2⁻¹ : ℂ) ha

lemma rightSqrt_star (z : ℂ) : rightSqrt (star z) = star (rightSqrt z) := by
  have he : rightProjection (star z) = star (rightProjection z) := by
    apply Complex.ext <;> simp [rightProjection]
  rw [rightSqrt, he, sqrt_star_of_re_nonneg (by rw [rightProjection_re]; positivity)]
  rfl

lemma sqrt_I_mul_lower_closed {z : ℂ} (hr : 0 ≤ z.re) (hi : z.im ≤ 0) :
    sqrt (I * z) = triangleKappa * sqrt z := by
  rcases hi.eq_or_lt with hi | hi
  · have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [he, middle_sqrt_real hr]
    rcases hr.eq_or_lt with hr | hr
    · simp [← hr]
    · apply eq_of_square_of_re_pos
      · rw [lowerSqrt_square, mul_pow, triangleKappa_square]
        norm_cast
        rw [Real.sq_sqrt hr.le]
      · exact lowerSqrt_re_pos_of_im_pos (by simpa [mul_im] using hr)
      · simpa [mul_re] using mul_pos triangleKappa_re_pos (Real.sqrt_pos.mpr hr)
  · exact sqrt_I_mul_of_im_neg hi

lemma rightSqrt_rotated_star {z : ℂ} (hr : 0 ≤ z.re) (hi : z.im ≤ 0) :
    rightSqrt (-I * star z) = star triangleKappa * star (rightSqrt z) := by
  have hr' : 0 ≤ (-I * star z).re := by simpa [mul_re] using neg_nonneg.mpr hi
  have hrI : 0 ≤ (I * z).re := by simpa [mul_re] using neg_nonneg.mpr hi
  rw [rightSqrt_eq hr', show -I * star z = star (I * z) by simp,
    sqrt_star_of_re_nonneg hrI, sqrt_I_mul_lower_closed hr hi, star_mul, rightSqrt_eq hr]
  ring


lemma positiveTriangleSheet_conjugate {x : ℝ} (_hx : 0 < x) {u : ℂ}
    (hr : u.re ≤ (positiveRoot 0 x).re)
    (hl : (positiveRoot 0 x).im ≤ u.im) (hu : u.im ≤ (positiveRoot 1 x).im) :
    rootTriangleSheet (fun k => positiveRoot k x) (star u) =
      star (rootTriangleSheet (fun k => positiveRoot k x) u) := by
  have h1 : star (positiveRoot 2 x) = positiveRoot 2 x := by
    apply Complex.ext <;> simp [positiveRoot1_im_zero]
  have h2 := positiveRoots_conjugate x
  have h3 : star (positiveRoot 1 x) = positiveRoot 0 x := by rw [h2, star_star]
  have ha : star u - positiveRoot 2 x = star (u - positiveRoot 2 x) := by
    rw [star_sub, h1]
  have hb : I * (star u - positiveRoot 1 x) = -I * star (positiveRoot 0 x - u) := by
    rw [star_sub, h2]
    ring
  have hI : star (I : ℂ) = -I := by simp
  have hc : positiveRoot 0 x - star u = -I * star (I * (u - positiveRoot 1 x)) := by
    simp only [star_mul, star_sub, hI, h3]
    linear_combination (positiveRoot 0 x - star u) * I_sq
  have hbr : 0 ≤ (I * (u - positiveRoot 1 x)).re := by
    simpa [mul_re] using sub_nonneg.mpr hu
  have hbi : (I * (u - positiveRoot 1 x)).im ≤ 0 := by
    have he : (positiveRoot 1 x).re = (positiveRoot 0 x).re := by simp [h2]
    simpa [mul_im, he] using sub_nonpos.mpr hr
  have hcr : 0 ≤ (positiveRoot 0 x - u).re := by simpa using sub_nonneg.mpr hr
  have hci : (positiveRoot 0 x - u).im ≤ 0 := by simpa using sub_nonpos.mpr hl
  have hk : triangleKappa * star triangleKappa ^ 2 = star triangleKappa := by
    rw [← star_pow, triangleKappa_square, hI]
    linear_combination -I * triangleKappa_star - star triangleKappa * I_sq
  unfold rootTriangleSheet
  rw [ha, hb, hc, rightSqrt_star, rightSqrt_rotated_star hcr hci,
    rightSqrt_rotated_star hbr hbi]
  have hd : star ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simp
  simp only [star_mul, star_div₀, hd]
  linear_combination
    (star (rightSqrt (u - positiveRoot 2 x)) *
      star (rightSqrt (I * (u - positiveRoot 1 x))) *
        star (rightSqrt (positiveRoot 0 x - u)) / ((Real.sqrt 3 : ℝ) : ℂ)) * hk

lemma positiveTriangle_first {x : ℝ} (hx : 0 < x) :
    rootTrianglePeriod (fun k => positiveRoot k x) 0 =
      -star (rootTrianglePeriod (fun k => positiveRoot k x) 2) := by
  have hp (t : ℝ) : rootTrianglePoint (fun k => positiveRoot k x) 0 t =
      star (rootTrianglePoint (fun k => positiveRoot k x) 2 (1 - t)) := by
    have h1 : star (positiveRoot 2 x) = positiveRoot 2 x := by
      apply Complex.ext <;> simp [positiveRoot1_im_zero]
    norm_num [rootTrianglePoint, rootTriangleVertex, star_add, star_sub, star_mul,
      h1, ← positiveRoots_conjugate x]
    ring
  have hv : rootTriangleVelocity (fun k => positiveRoot k x) 0 =
      -star (rootTriangleVelocity (fun k => positiveRoot k x) 2) := by
    have h1 : star (positiveRoot 2 x) = positiveRoot 2 x := by
      apply Complex.ext <;> simp [positiveRoot1_im_zero]
    simp [rootTriangleVelocity, rootTriangleVertex, h1, ← positiveRoots_conjugate x]
  have he : rootTrianglePeriod (fun k => positiveRoot k x) 0 =
      ∫ t : ℝ in (0 : ℝ)..1,
        -star (rootTriangleSheet (fun k => positiveRoot k x)
          (rootTrianglePoint (fun k => positiveRoot k x) 2 (1 - t)) *
            rootTriangleVelocity (fun k => positiveRoot k x) 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    have hloc := positiveRoot_locations hx
    have hup : (positiveRoot 0 x).im < (positiveRoot 1 x).im := by
      rw [positiveRoots_conjugate]
      simp only [Complex.star_def, conj_im]
      linarith [hloc.2.2.2.1]
    have hr : (rootTrianglePoint (fun k => positiveRoot k x) 2 (1 - t)).re ≤
        (positiveRoot 0 x).re := by
      norm_num [rootTrianglePoint, rootTriangleVertex, mul_re, mul_im]
      nlinarith [ht'.1, ht'.2, hloc.1, hloc.2.2.1]
    have hl : (positiveRoot 0 x).im ≤
        (rootTrianglePoint (fun k => positiveRoot k x) 2 (1 - t)).im := by
      norm_num [rootTrianglePoint, rootTriangleVertex, mul_re, mul_im,
        positiveRoot1_im_zero]
      nlinarith [ht'.1, ht'.2, hloc.2.2.2.1]
    have hu : (rootTrianglePoint (fun k => positiveRoot k x) 2 (1 - t)).im ≤
        (positiveRoot 1 x).im := by
      norm_num [rootTrianglePoint, rootTriangleVertex, mul_re, mul_im,
        positiveRoot1_im_zero]
      have htneg : t * (positiveRoot 0 x).im ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht'.1 hloc.2.2.2.1.le
      have hbpos : 0 < (positiveRoot 1 x).im := by
        rw [positiveRoots_conjugate]
        simpa using neg_pos.mpr hloc.2.2.2.1
      nlinarith
    change rootTriangleSheet (fun k => positiveRoot k x)
        (rootTrianglePoint (fun k => positiveRoot k x) 0 t) *
          rootTriangleVelocity (fun k => positiveRoot k x) 0 = _
    rw [hp, positiveTriangleSheet_conjugate hx hr hl hu, hv]
    dsimp only
    rw [star_mul]
    ring
  rw [he, intervalIntegral.integral_neg]
  have hflip := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => star (rootTriangleSheet (fun k => positiveRoot k x)
      (rootTrianglePoint (fun k => positiveRoot k x) 2 t) *
        rootTriangleVelocity (fun k => positiveRoot k x) 2)) (a := (0 : ℝ)) (b := 1) 1
  rw [show (∫ t : ℝ in (0 : ℝ)..1,
      star (rootTriangleSheet (fun k => positiveRoot k x)
        (rootTrianglePoint (fun k => positiveRoot k x) 2 (1 - t)) *
          rootTriangleVelocity (fun k => positiveRoot k x) 2)) =
      ∫ t : ℝ in (0 : ℝ)..1,
        star (rootTriangleSheet (fun k => positiveRoot k x)
          (rootTrianglePoint (fun k => positiveRoot k x) 2 t) *
            rootTriangleVelocity (fun k => positiveRoot k x) 2) from by
      simpa only [sub_self, sub_zero] using hflip]
  change -(∫ t : ℝ in (0 : ℝ)..1, (starRingEnd ℂ)
    (rootTriangleSheet (fun k => positiveRoot k x)
      (rootTrianglePoint (fun k => positiveRoot k x) 2 t) *
        rootTriangleVelocity (fun k => positiveRoot k x) 2)) = _
  rw [intervalIntegral.intervalIntegral_conj]
  rfl

/-- A genuine conjugate-bank and triangle identity, not PF fitting at a point. -/
theorem positiveHat_conjugate_relation {x : ℝ} (hx : 0 < x) :
    positiveHat x = positiveJ x - star (positiveJ x) := by
  have hh := positiveTriangle_period_zero hx
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
  simp only [Fin.sum_univ_zero, add_zero] at hh
  change rootTrianglePeriod (fun k => positiveRoot k x) 0 +
    (rootTrianglePeriod (fun k => positiveRoot k x) 1 +
      rootTrianglePeriod (fun k => positiveRoot k x) 2) = 0 at hh
  rw [positiveTriangle_first hx, positiveTriangle_second hx, positiveTriangle_third hx] at hh
  simp only [star_div₀, star_ofNat] at hh
  linear_combination -(2 : ℂ) * hh


lemma positiveHatRadicand_re {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 < (positiveRoot 1 x - positiveRoot 2 x + positiveScale23 x * (t : ℂ)).re := by
  have hh := positiveRoot_locations hx
  simp only [positiveScale23, sub_re, add_re, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, positiveRoots_conjugate, Complex.star_def, conj_re]
  linarith [hh.1, hh.2.2.1]

lemma positiveHatIntegral_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (rightKernelIntegral (positiveRoot 1 x - positiveRoot 2 x, positiveScale23 x)).re := by
  let f := fun t : ℝ => (segmentWeight t : ℂ) *
    rightSqrt (positiveRoot 1 x - positiveRoot 2 x + positiveScale23 x * (t : ℂ))
  have hf : Continuous f := by
    apply (Complex.continuous_ofReal.comp segmentWeight_continuous).mul
    apply rightSqrt_continuous.comp
    fun_prop
  have hR (t : ℝ) :
      0 < (rightSqrt (positiveRoot 1 x - positiveRoot 2 x +
        positiveScale23 x * (t : ℂ))).re := by
    rw [rightSqrt_eq (positiveHatRadicand_re hx t).le]
    exact lowerSqrt_re_pos_of_re_pos (positiveHatRadicand_re hx t)
  have hn (t : ℝ) : 0 ≤ (f t).re := by
    simpa [f, mul_re] using mul_nonneg (segmentWeight_nonneg t) (hR t).le
  have hpos : 0 < (f (1 / 2)).re := by
    have hq : 0 < segmentWeight (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    simpa [f, mul_re] using mul_pos hq (hR (1 / 2))
  have hh : 0 < ∫ t : ℝ in (0 : ℝ)..1, (f t).re := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      (Complex.continuous_re.comp hf).continuousOn
    · intro t _ht
      exact hn t
    · exact ⟨1 / 2, by norm_num, hpos⟩
  have he : (rightKernelIntegral
      (positiveRoot 1 x - positiveRoot 2 x, positiveScale23 x)).re =
      ∫ t : ℝ in (0 : ℝ)..1, (f t).re :=
    (intervalIntegral.intervalIntegral_re (hf.intervalIntegrable 0 1)).symm
  rwa [he]

lemma positiveHat_coefficient (x : ℝ) :
    positiveHat x = ((8 * (positiveRoot 0 x).im ^ 2 / Real.sqrt 3 : ℝ) : ℂ) * I *
      rightKernelIntegral (positiveRoot 1 x - positiveRoot 2 x, positiveScale23 x) := by
  have ha : positiveScale23 x = 2 * I * ((positiveRoot 0 x).im : ℂ) := by
    rw [positiveScale23, positiveRoots_conjugate]
    apply Complex.ext <;> norm_num [mul_re, mul_im]
    ring
  have hc : (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) * positiveScale23 x ^ 2 =
      ((8 * (positiveRoot 0 x).im ^ 2 / Real.sqrt 3 : ℝ) : ℂ) * I := by
    rw [ha, mul_pow, show (2 * I : ℂ) ^ 2 = -4 by linear_combination (4 : ℂ) * I_sq]
    push_cast
    ring
  unfold positiveHat
  rw [hc]

lemma positiveHat_im_pos {x : ℝ} (hx : 0 < x) : 0 < (positiveHat x).im := by
  let c : ℝ := 8 * (positiveRoot 0 x).im ^ 2 / Real.sqrt 3
  have he : positiveHat x = (c : ℂ) * I *
      rightKernelIntegral (positiveRoot 1 x - positiveRoot 2 x, positiveScale23 x) :=
    positiveHat_coefficient x
  rw [he]
  have hc : 0 < c :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_neg (positiveRoot_locations hx).2.2.2.1))
      (Real.sqrt_pos.mpr (by norm_num))
  change 0 < (((c : ℂ) * I) *
    rightKernelIntegral (positiveRoot 1 x - positiveRoot 2 x, positiveScale23 x)).im
  simpa only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
    sub_zero, zero_add, add_zero, mul_one] using mul_pos hc (positiveHatIntegral_re_pos hx)

lemma positiveJ_im_pos {x : ℝ} (hx : 0 < x) : 0 < (positiveJ x).im := by
  have hh := positiveHat_im_pos hx
  rw [positiveHat_conjugate_relation hx] at hh
  have hi : 0 < 2 * (positiveJ x).im := by
    simpa only [sub_im, Complex.star_def, conj_im, sub_neg_eq_add, ← two_mul] using hh
  linarith

lemma positiveJ_norm_lower {x : ℝ} (hx : 0 < x) : (1 / 32 : ℝ) ≤ ‖positiveJ x‖ := by
  have := upper_real_neBot x
  apply ge_of_tendsto (positiveJ_upper_trace hx).norm
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact globalOriginalJ_norm_lower hs

lemma positiveJ_ne_zero {x : ℝ} (hx : 0 < x) : positiveJ x ≠ 0 := by
  intro he
  have hh := positiveJ_norm_lower hx
  norm_num [he] at hh
lemma positiveHat_ne_zero {x : ℝ} (hx : 0 < x) : positiveHat x ≠ 0 := by
  intro he
  have hh := positiveHat_im_pos hx
  simp [he] at hh


lemma positiveMagnitude_continuous : Continuous positiveMagnitude := by
  unfold positiveMagnitude middleA
  fun_prop
lemma positiveLog_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt positiveLog x := by
  have hm : positiveMagnitude x ≠ 0 := (lt_trans zero_lt_one (positiveMagnitude_gt_one hx)).ne'
  have hl : ContinuousAt (fun t => Real.log (positiveMagnitude t)) x :=
    (Real.continuousAt_log hm).comp positiveMagnitude_continuous.continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp hl).sub continuousAt_const
lemma positiveRoot_continuousAt (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (positiveRoot k) x := by
  have hz : ContinuousAt positiveZ x :=
    Complex.continuous_exp.continuousAt.comp ((positiveLog_continuousAt hx).div_const (3 : ℂ))
  have hw : ContinuousAt (positiveW k) x := continuousAt_const.mul hz
  exact (continuousAt_const.add hw).add (hw.inv₀ (positiveW_ne_zero k x))

lemma positiveJ_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt positiveJ x := by
  have ha : ContinuousAt positiveScale31 x :=
    (positiveRoot_continuousAt 0 hx).sub (positiveRoot_continuousAt 2 hx)
  have hb : ContinuousAt positiveScale23 x :=
    (positiveRoot_continuousAt 0 hx).sub (positiveRoot_continuousAt 1 hx)
  have hζ : ContinuousAt positiveZeta x := hb.div ha (positiveScale31_ne_zero hx)
  have hs := (Complex.continuousAt_sqrt (Or.inl (positiveScale31_re_pos hx).le)).comp ha
  exact (((continuousAt_const.mul (ha.pow 2)).mul hs).mul
    (lowerKernelIntegral_continuous.continuousAt.comp hζ))
lemma positiveHat_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt positiveHat x := by
  have ha : ContinuousAt positiveScale23 x :=
    (positiveRoot_continuousAt 0 hx).sub (positiveRoot_continuousAt 1 hx)
  have hb := (positiveRoot_continuousAt 1 hx).sub (positiveRoot_continuousAt 2 hx)
  exact (continuousAt_const.mul (ha.pow 2)).mul
    (rightKernelIntegral_continuous.continuousAt.comp (hb.prodMk ha))

def positiveSchwarz (x : ℝ) : ℂ := positiveHat x / positiveJ x

theorem positiveSchwarz_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto globalOriginalSchwarz (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (positiveSchwarz x)) :=
  (positiveHat_upper_trace hx).div (positiveJ_upper_trace hx) (positiveJ_ne_zero hx)
lemma positiveSchwarz_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt positiveSchwarz x :=
  (positiveHat_continuousAt hx).div (positiveJ_continuousAt hx) (positiveJ_ne_zero hx)
lemma positiveSchwarz_ne_zero {x : ℝ} (hx : 0 < x) : positiveSchwarz x ≠ 0 :=
  div_ne_zero (positiveHat_ne_zero hx) (positiveJ_ne_zero hx)

end WP.Analysis.PainleveUnboundedSchwarz
