import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzMinusEndpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The actual upper middle boundary, with the original two calibrated periods.
No assertion about the other real rays or global univalence is made here. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveSchwarzMiddle
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open scoped Topology

def middleClosed : Set ℝ := Icc (-4 / 3) 0
def middleOpen : Set ℝ := Ioo (-4 / 3) 0
def middleA (x : ℝ) : ℝ := -1 - 3 * x / 2
def middleQ (x : ℝ) : ℂ := (middleA x : ℂ) - I * (Real.sqrt (1 - middleA x ^ 2) : ℂ)
def middleLog (x : ℝ) : ℂ := -I * (Real.arccos (middleA x) : ℂ)
def middleZ (x : ℝ) : ℂ := exp (middleLog x / 3)
def middleW (k : Fin 3) (x : ℝ) : ℂ := cardanoOmega ^ k.val * middleZ x
def middleRoot (k : Fin 3) (x : ℝ) : ℂ := -1 + middleW k x + (middleW k x)⁻¹

lemma middleA_bounds {x : ℝ} (hx : x ∈ middleClosed) : -1 ≤ middleA x ∧ middleA x ≤ 1 := by
  change -4 / 3 ≤ x ∧ x ≤ 0 at hx
  dsimp [middleA]
  constructor <;> linarith [hx.1, hx.2]
lemma middleA_strict {x : ℝ} (hx : x ∈ middleOpen) : -1 < middleA x ∧ middleA x < 1 := by
  change -4 / 3 < x ∧ x < 0 at hx
  dsimp [middleA]
  constructor <;> linarith [hx.1, hx.2]

lemma middleQ_exp {x : ℝ} (hx : x ∈ middleClosed) : exp (middleLog x) = middleQ x := by
  have hA := middleA_bounds hx
  apply Complex.ext <;> simp [middleLog, middleQ, Complex.exp_re, Complex.exp_im,
    Real.cos_arccos hA.1 hA.2, Real.sin_arccos]
lemma middleQ_ne_zero {x : ℝ} (hx : x ∈ middleClosed) : middleQ x ≠ 0 := by
  rw [← middleQ_exp hx]
  exact exp_ne_zero _
lemma middleQ_im_neg {x : ℝ} (hx : x ∈ middleOpen) : (middleQ x).im < 0 := by
  have hA := middleA_strict hx
  have hh : 0 < 1 - middleA x ^ 2 := by nlinarith
  simpa [middleQ] using neg_neg_of_pos (Real.sqrt_pos.mpr hh)

lemma middle_sqrt_real {r : ℝ} (hr : 0 ≤ r) : sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [lowerSqrt_eq_upperFormula (by simp)]
  simp [lowerUpperSqrtFormula, abs_of_nonneg hr, show (r + r) / 2 = r by ring]

lemma cardanoA_upper_trace (x : ℝ) :
    Tendsto cardanoA (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (middleA x : ℂ)) := by
  have hc : Continuous cardanoA := by unfold cardanoA; fun_prop
  have he : cardanoA (x : ℂ) = (middleA x : ℂ) := by simp [cardanoA, middleA]
  rw [← he]
  exact (hc.continuousAt (x := (x : ℂ))).tendsto.mono_left nhdsWithin_le_nhds

/-- The incoming lower Cardano radical is fixed before taking real traces. -/
lemma cardanoQ_upper_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto cardanoQ (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (middleQ x)) := by
  have hA := middleA_bounds hx
  have h1 := (cardanoA_upper_trace x).sub_const (1 : ℂ)
  have h2 := (cardanoA_upper_trace x).add_const (1 : ℂ)
  have h1' : Tendsto (fun s => sqrt (cardanoA s - 1))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (lowerBankSqrt ((middleA x : ℂ) - 1))) := by
    have hh := lowerBankSqrt_continuous.continuousAt.tendsto.comp h1
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (sqrt_eq_lowerBank (by simpa using cardanoA_im hs)).symm
  have h2r : 0 ≤ (((middleA x : ℂ) + 1).re) := by simp; linarith [hA.1]
  have h2' := (Complex.continuousAt_sqrt (Or.inl h2r)).tendsto.comp h2
  have hh := (cardanoA_upper_trace x).add (h1'.mul h2')
  have hv1 : lowerBankSqrt ((middleA x : ℂ) - 1) =
      -(Real.sqrt (1 - middleA x) : ℂ) * I := by
    rw [show (middleA x : ℂ) - 1 = -((1 - middleA x : ℝ) : ℂ) by push_cast; ring]
    exact lowerBankSqrt_negative (by linarith [hA.2])
  have hv2 : sqrt ((middleA x : ℂ) + 1) = (Real.sqrt (middleA x + 1) : ℂ) := by
    rw [← ofReal_one, ← ofReal_add]
    exact middle_sqrt_real (by linarith [hA.1])
  have hv : (middleA x : ℂ) + lowerBankSqrt ((middleA x : ℂ) - 1) *
      sqrt ((middleA x : ℂ) + 1) = middleQ x := by
    rw [hv1, hv2]
    have hr : Real.sqrt (1 - middleA x) * Real.sqrt (middleA x + 1) =
        Real.sqrt (1 - middleA x ^ 2) := by
      rw [← Real.sqrt_mul (by linarith [hA.2])]
      congr 1
      ring
    have hr' := congrArg (fun r : ℝ => (r : ℂ)) hr
    push_cast at hr'
    unfold middleQ
    linear_combination -I * hr'
  rw [hv] at hh
  exact hh

lemma cardanoLog_upper_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto (fun s => log (cardanoQ s)) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleLog x)) := by
  by_cases hx0 : x = 0
  · subst x
    have he : middleQ 0 = (-1 : ℂ) := by norm_num [middleQ, middleA]
    have hQ : Tendsto cardanoQ (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ))
        (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [he, ofReal_zero] using cardanoQ_upper_trace hx
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact cardanoQ_im hs
    have hh := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := (-1 : ℂ)) (by norm_num) (by norm_num)).comp hQ
    simpa [middleLog, middleA, mul_comm, Function.comp_def] using hh
  · have hA := middleA_bounds hx
    have hxneg : x < 0 := lt_of_le_of_ne hx.2 hx0
    have hθ : Real.arccos (middleA x) < Real.pi :=
      Real.arccos_lt_pi.mpr (by dsimp [middleA]; linarith)
    have hlog : log (middleQ x) = middleLog x := by
      rw [← middleQ_exp hx]
      apply Complex.log_exp
      · simp only [middleLog, mul_im, I_re, ofReal_im, zero_mul,
          neg_im, I_im, neg_mul, one_mul, ofReal_re, zero_add]
        linarith
      · simp only [middleLog, mul_im, I_re, ofReal_im, zero_mul,
          neg_im, I_im, neg_mul, one_mul, ofReal_re, zero_add]
        linarith [Real.arccos_nonneg (middleA x), Real.pi_pos]
    have hslit : middleQ x ∈ slitPlane := by
      by_cases hm : x = -4 / 3
      · subst x
        left
        norm_num [middleQ, middleA]
      · right
        have hx' : x ∈ middleOpen :=
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hm), lt_of_le_of_ne hx.2 hx0⟩
        exact (middleQ_im_neg hx').ne
    rw [← hlog]
    exact (continuousAt_clog hslit).tendsto.comp (cardanoQ_upper_trace hx)

lemma middleW_norm (k : Fin 3) (x : ℝ) : ‖middleW k x‖ = 1 := by
  have hO : ‖cardanoOmega‖ = 1 := by simp [cardanoOmega, norm_exp, mul_re]
  have hZ : ‖middleZ x‖ = 1 := by
    simp [middleZ, middleLog, norm_exp]
  simp [middleW, norm_pow, hO, hZ]
lemma middleRoot_im_zero (k : Fin 3) (x : ℝ) : (middleRoot k x).im = 0 := by
  have hn : normSq (middleW k x) = 1 := by rw [normSq_eq_norm_sq, middleW_norm]; norm_num
  simp [middleRoot, Complex.inv_def, hn]

/-- All three boundary roots are actual incoming Cardano roots, not freely chosen roots. -/
theorem cardanoRoot_upper_trace (k : Fin 3) {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto (cardanoRoot k) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (middleRoot k x)) := by
  have hZ := Complex.continuous_exp.continuousAt.tendsto.comp
    ((cardanoLog_upper_trace hx).div_const (3 : ℂ))
  have hW : Tendsto (cardanoW k) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleW k x)) :=
    tendsto_const_nhds.mul hZ
  have hn : middleW k x ≠ 0 := by
    intro he
    have hh := middleW_norm k x
    rw [he, norm_zero] at hh
    norm_num at hh
  have h0 : Tendsto (fun _ : ℂ => (-1 : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-1 : ℂ)) := tendsto_const_nhds
  exact (h0.add hW).add (hW.inv₀ hn)

lemma middleRoot_continuous (k : Fin 3) : Continuous (middleRoot k) := by
  have hW : Continuous (middleW k) := by
    unfold middleW middleZ middleLog middleA
    fun_prop
  have hn (x : ℝ) : middleW k x ≠ 0 := by
    intro he
    have hh := middleW_norm k x
    rw [he, norm_zero] at hh
    norm_num at hh
  exact (continuous_const.add hW).add (hW.inv₀ hn)

lemma upper_real_neBot (x : ℝ) : NeBot (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) := by
  have ht : Tendsto (fun t : ℝ => (x : ℂ) + I * (t : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => (x : ℂ) + I * (t : ℂ)) := by fun_prop
      simpa only [ofReal_zero, mul_zero, add_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact ht.neBot

lemma middle_roots_vieta {x : ℝ} (hx : x ∈ middleClosed) :
    middleRoot 2 x + middleRoot 1 x + middleRoot 0 x = -3 ∧
      middleRoot 2 x * middleRoot 1 x + middleRoot 1 x * middleRoot 0 x +
        middleRoot 0 x * middleRoot 2 x = 0 := by
  have := upper_real_neBot x
  have h1 : Tendsto nativeRoot1 (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleRoot 2 x)) := cardanoRoot_upper_trace 2 hx
  have h2 : Tendsto nativeRoot2 (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleRoot 1 x)) := cardanoRoot_upper_trace 1 hx
  have h3 : Tendsto nativeRoot3 (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleRoot 0 x)) := cardanoRoot_upper_trace 0 hx
  constructor
  · have hc : Tendsto (fun s => nativeRoot1 s + nativeRoot2 s + nativeRoot3 s)
        (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-3 : ℂ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (actual_roots_sum hs).symm
    exact tendsto_nhds_unique ((h1.add h2).add h3) hc
  · have hc : Tendsto (fun s => nativeRoot1 s * nativeRoot2 s +
        nativeRoot2 s * nativeRoot3 s + nativeRoot3 s * nativeRoot1 s)
        (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (0 : ℂ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (actual_roots_pairwise_sum hs).symm
    exact tendsto_nhds_unique (((h1.mul h2).add (h2.mul h3)).add (h3.mul h1)) hc

lemma middleRoot_cubic (k : Fin 3) {x : ℝ} (hx : x ∈ middleClosed) :
    nativeCubic (middleRoot k x) (x : ℂ) = 0 := by
  have := upper_real_neBot x
  have hc : Tendsto (fun s => nativeCubic (cardanoRoot k s) s)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (0 : ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (cardanoRoot_equation k hs).symm
  have hid : Tendsto (id : ℂ → ℂ) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (x : ℂ)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hh : Tendsto (fun s => nativeCubic (cardanoRoot k s) s)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (nativeCubic (middleRoot k x) (x : ℂ))) := by
    unfold nativeCubic
    exact (((cardanoRoot_upper_trace k hx).pow 3 |>.div_const (3 : ℂ)).add
      ((cardanoRoot_upper_trace k hx).pow 2)).add hid
  exact tendsto_nhds_unique hh hc

lemma middle_roots_order_le {x : ℝ} (hx : x ∈ middleClosed) :
    (middleRoot 2 x).re ≤ (middleRoot 1 x).re ∧
      (middleRoot 1 x).re ≤ (middleRoot 0 x).re := by
  have := upper_real_neBot x
  have h1 := Complex.continuous_re.continuousAt.tendsto.comp (cardanoRoot_upper_trace 2 hx)
  have h2 := Complex.continuous_re.continuousAt.tendsto.comp (cardanoRoot_upper_trace 1 hx)
  have h3 := Complex.continuous_re.continuousAt.tendsto.comp (cardanoRoot_upper_trace 0 hx)
  constructor
  · apply le_of_tendsto_of_tendsto h1 h2
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (actual_roots_re_order hs).1.le
  · apply le_of_tendsto_of_tendsto h2 h3
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (actual_roots_re_order hs).2.le

lemma middle_roots_distinct {x : ℝ} (hx : x ∈ middleOpen) :
    middleRoot 2 x ≠ middleRoot 1 x ∧ middleRoot 1 x ≠ middleRoot 0 x := by
  have hxC : x ∈ middleClosed := ⟨hx.1.le, hx.2.le⟩
  have hs := (middle_roots_vieta hxC).1
  have hp := (middle_roots_vieta hxC).2
  have solve (a b : ℂ) (hS : 2 * a + b = -3) (hP : a ^ 2 + 2 * a * b = 0)
      (hC : nativeCubic a (x : ℂ) = 0) : False := by
    have he : a * (a + 2) = 0 := by linear_combination -(1 / 3 : ℂ) * hP +
      (2 / 3 : ℂ) * a * hS
    rcases mul_eq_zero.mp he with he | he
    · rw [he] at hC
      have hx0 : x = 0 := by simpa [nativeCubic] using hC
      linarith [hx.2]
    · have he' : a = -2 := add_eq_zero_iff_eq_neg.mp he
      rw [he'] at hC
      have hx0 : (x : ℂ) = -4 / 3 := by unfold nativeCubic at hC; linear_combination hC
      have hh := congrArg Complex.re hx0
      norm_num at hh
      linarith [hx.1]
  constructor
  · intro he
    rw [he] at hs hp
    apply solve (middleRoot 1 x) (middleRoot 0 x)
    · linear_combination hs
    · linear_combination hp
    · exact middleRoot_cubic 1 hxC
  · intro he
    rw [he] at hs hp
    apply solve (middleRoot 0 x) (middleRoot 2 x)
    · linear_combination hs
    · linear_combination hp
    · exact middleRoot_cubic 0 hxC

lemma middle_roots_order {x : ℝ} (hx : x ∈ middleOpen) :
    (middleRoot 2 x).re < (middleRoot 1 x).re ∧
      (middleRoot 1 x).re < (middleRoot 0 x).re := by
  have hle := middle_roots_order_le ⟨hx.1.le, hx.2.le⟩
  have hne := middle_roots_distinct hx
  have hR (j k : Fin 3) (hne : middleRoot j x ≠ middleRoot k x) :
      (middleRoot j x).re ≠ (middleRoot k x).re := by
    intro he
    apply hne
    apply Complex.ext
    · exact he
    · rw [middleRoot_im_zero, middleRoot_im_zero]
  exact ⟨lt_of_le_of_ne hle.1 (hR 2 1 hne.1), lt_of_le_of_ne hle.2 (hR 1 0 hne.2)⟩

def middleR1 (x : ℝ) : ℝ := (middleRoot 2 x).re
def middleR2 (x : ℝ) : ℝ := (middleRoot 1 x).re
def middleR3 (x : ℝ) : ℝ := (middleRoot 0 x).re
def middleGap12 (x : ℝ) : ℝ := middleR2 x - middleR1 x
def middleGap23 (x : ℝ) : ℝ := middleR3 x - middleR2 x
def middlePoint12 (x t : ℝ) : ℝ := middleR1 x + middleGap12 x * t
def middlePoint23 (x t : ℝ) : ℝ := middleR2 x + middleGap23 x * t

def middleQuadratureAForm (x t : ℝ) : ℝ :=
  middleGap12 x ^ 2 / Real.sqrt 3 * segmentWeight t *
    Real.sqrt (middleR3 x - middlePoint12 x t)
def middleQuadratureBForm (x t : ℝ) : ℝ :=
  middleGap23 x ^ 2 / Real.sqrt 3 * segmentWeight t *
    Real.sqrt (middlePoint23 x t - middleR1 x)
def middleQuadratureA (x : ℝ) : ℝ := 2 * ∫ t : ℝ in (0 : ℝ)..1, middleQuadratureAForm x t
def middleQuadratureB (x : ℝ) : ℝ := 2 * ∫ t : ℝ in (0 : ℝ)..1, middleQuadratureBForm x t

def middleTriangleVertex (x : ℝ) : Fin 4 → ℂ :=
  ![middleRoot 2 x, middleRoot 1 x, middleRoot 0 x, middleRoot 2 x]
def middleTriangleCoordinate (x : ℝ) (i : Fin 3) (t : ℝ) : ℂ :=
  middleTriangleVertex x i.castSucc + (t : ℂ) *
    (middleTriangleVertex x i.succ - middleTriangleVertex x i.castSucc)
def middleTriangleVelocity (x : ℝ) (i : Fin 3) : ℂ :=
  middleTriangleVertex x i.succ - middleTriangleVertex x i.castSucc

def middleTriangleSheet (x : ℝ) (u : ℂ) : ℂ :=
  triangleKappa / ((Real.sqrt 3 : ℝ) : ℂ) * sqrt (u - middleRoot 2 x) *
    sqrt (I * (u - middleRoot 1 x)) * sqrt (middleRoot 0 x - u)
def middleTriangleForm (x : ℝ) (i : Fin 3) (t : ℝ) : ℂ :=
  middleTriangleSheet x (middleTriangleCoordinate x i t) * middleTriangleVelocity x i

def middleHatTrace (x : ℝ) : ℂ := -I * (middleQuadratureB x : ℂ)
def middleSchwarzBoundary (x : ℝ) : ℂ := middleHatTrace x / positiveNote9Period (x : ℂ)

lemma middleRoot_eq_real (k : Fin 3) (x : ℝ) : middleRoot k x = ((middleRoot k x).re : ℂ) := by
  apply Complex.ext <;> simp [middleRoot_im_zero]

lemma middleQuadrature_forms_continuous :
    Continuous (fun v : ℝ × ℝ => middleQuadratureAForm v.1 v.2) ∧
      Continuous (fun v : ℝ × ℝ => middleQuadratureBForm v.1 v.2) := by
  have h1 : Continuous middleR1 := Complex.continuous_re.comp (middleRoot_continuous 2)
  have h2 : Continuous middleR2 := Complex.continuous_re.comp (middleRoot_continuous 1)
  have h3 : Continuous middleR3 := Complex.continuous_re.comp (middleRoot_continuous 0)
  constructor <;> simp only [middleQuadratureAForm, middleQuadratureBForm, middleGap12,
    middleGap23, middlePoint12, middlePoint23, segmentWeight] <;> fun_prop

lemma middleQuadratureA_continuous : Continuous middleQuadratureA := by
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := middleQuadratureAForm) middleQuadrature_forms_continuous.1 0 1).const_mul 2
lemma middleQuadratureB_continuous : Continuous middleQuadratureB := by
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := middleQuadratureBForm) middleQuadrature_forms_continuous.2 0 1).const_mul 2

lemma middleTriangleVertex_upper_trace (j : Fin 4) {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto (fun s => triangleVertex s j) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleTriangleVertex x j)) := by
  fin_cases j
  · exact cardanoRoot_upper_trace 2 hx
  · exact cardanoRoot_upper_trace 1 hx
  · exact cardanoRoot_upper_trace 0 hx
  · exact cardanoRoot_upper_trace 2 hx

lemma middleTriangleCoordinate_upper_trace (i : Fin 3) (t : ℝ) {x : ℝ}
    (hx : x ∈ middleClosed) :
    Tendsto (fun s => triangleCoordinate s i t) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleTriangleCoordinate x i t)) :=
  (middleTriangleVertex_upper_trace i.castSucc hx).add
    (tendsto_const_nhds.mul ((middleTriangleVertex_upper_trace i.succ hx).sub
      (middleTriangleVertex_upper_trace i.castSucc hx)))

lemma middleTriangleVelocity_upper_trace (i : Fin 3) {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto (fun s => triangleVelocity s i) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleTriangleVelocity x i)) :=
  (middleTriangleVertex_upper_trace i.succ hx).sub
    (middleTriangleVertex_upper_trace i.castSucc hx)

lemma middleTriangleCoordinate_bounds {x : ℝ} (hx : x ∈ middleClosed) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (middleRoot 2 x).re ≤ (middleTriangleCoordinate x i t).re ∧
      (middleTriangleCoordinate x i t).re ≤ (middleRoot 0 x).re ∧
        (middleTriangleCoordinate x i t).im = 0 := by
  have hr := middle_roots_order_le hx
  fin_cases i <;> norm_num [middleTriangleCoordinate, middleTriangleVertex,
    mul_re, mul_im, middleRoot_im_zero] <;> refine ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

lemma middleTriangleForm_upper_trace (i : Fin 3) {x : ℝ} (hx : x ∈ middleClosed)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun s => triangleSheet s (triangleCoordinate s i t) * triangleVelocity s i)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (middleTriangleForm x i t)) := by
  have hC := middleTriangleCoordinate_upper_trace i t hx
  have h1 := hC.sub (cardanoRoot_upper_trace 2 hx)
  have h2 := (hC.sub (cardanoRoot_upper_trace 1 hx)).const_mul I
  have h3 := (cardanoRoot_upper_trace 0 hx).sub hC
  have hb := middleTriangleCoordinate_bounds hx i ht
  have hr1 : 0 ≤ (middleTriangleCoordinate x i t - middleRoot 2 x).re := by
    rw [sub_re]
    linarith [hb.1]
  have hr2 : 0 ≤ (I * (middleTriangleCoordinate x i t - middleRoot 1 x)).re := by
    simp [Complex.mul_re, hb.2.2, middleRoot_im_zero]
  have hr3 : 0 ≤ (middleRoot 0 x - middleTriangleCoordinate x i t).re := by
    rw [sub_re]
    linarith [hb.2.1]
  have hs1 := (Complex.continuousAt_sqrt (Or.inl hr1)).tendsto.comp h1
  have hs2 := (Complex.continuousAt_sqrt (Or.inl hr2)).tendsto.comp h2
  have hs3 := (Complex.continuousAt_sqrt (Or.inl hr3)).tendsto.comp h3
  have h0 : Tendsto (fun _ : ℂ => triangleKappa / ((Real.sqrt 3 : ℝ) : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (triangleKappa / ((Real.sqrt 3 : ℝ) : ℂ))) := tendsto_const_nhds
  exact (((h0.mul hs1).mul hs2).mul hs3).mul (middleTriangleVelocity_upper_trace i hx)

lemma middle_eventually_full {x : ℝ} (hx : x ∈ middleClosed) :
    ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (x : ℂ), s ∈ note9FullDomain := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (x : ℂ) (by norm_num : (0 : ℝ) < 1))] with s hs hb
  have hd : ‖s - (x : ℂ)‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hb
  have hxN : ‖(x : ℂ)‖ ≤ 4 / 3 := by
    rw [norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hs, ?_⟩
  have hn := norm_le_norm_sub_add s (x : ℂ)
  linarith

lemma triangleCoordinate_norm {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖triangleCoordinate s i t‖ < 4 := by
  have hv (j : Fin 4) : ‖triangleVertex s j‖ < 4 := by
    fin_cases j
    · exact (original_roots_norm hs).1
    · exact (original_roots_norm hs).2.1
    · exact (original_roots_norm hs).2.2
    · exact (original_roots_norm hs).1
  have he : triangleCoordinate s i t =
      (1 - t : ℝ) • triangleVertex s i.castSucc + t • triangleVertex s i.succ := by
    unfold triangleCoordinate
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [he]
  exact convex_pair_norm_lt_four (hv i.castSucc) (hv i.succ) ht

lemma triangleVelocity_norm {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 3) :
    ‖triangleVelocity s i‖ ≤ 8 := by
  have hv (j : Fin 4) : ‖triangleVertex s j‖ < 4 := by
    fin_cases j
    · exact (original_roots_norm hs).1
    · exact (original_roots_norm hs).2.1
    · exact (original_roots_norm hs).2.2
    · exact (original_roots_norm hs).1
  exact (norm_sub_le _ _).trans (by linarith [hv i.succ, hv i.castSucc])

lemma triangleSheet_norm_bound {s u : ℂ} (hs : s ∈ note9FullDomain) (hu : ‖u‖ ≤ 4) :
    ‖triangleSheet s u‖ ≤ 1000 := by
  have hsq : ‖triangleSheet s u‖ ^ 2 = ‖nativeCubic u s‖ := by
    simpa only [norm_pow] using congrArg norm (triangleSheet_square hs.1 u)
  have hP : ‖nativeCubic u s‖ ≤ ‖u‖ ^ 3 / 3 + ‖u‖ ^ 2 + ‖s‖ := by
    have h1 := norm_add_le (u ^ 3 / 3 + u ^ 2) s
    have h2 := norm_add_le (u ^ 3 / 3) (u ^ 2)
    have hh : ‖u ^ 3 / 3 + u ^ 2 + s‖ ≤ ‖u ^ 3 / 3‖ + ‖u ^ 2‖ + ‖s‖ := by
      linarith
    simpa only [nativeCubic, norm_div, norm_pow, Complex.norm_ofNat] using hh
  have h2 : ‖u‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg u]
  have h3 : ‖u‖ ^ 3 ≤ 64 := by
    have hh := pow_le_pow_left₀ (norm_nonneg u) hu 3
    norm_num at hh
    exact hh
  nlinarith [norm_nonneg (triangleSheet s u), hs.2]

lemma triangle_actual_form_integrable {s : ℂ} (hs : 0 < s.im) (i : Fin 3) :
    IntervalIntegrable (fun t => triangleSheet s (triangleCoordinate s i t) * triangleVelocity s i)
      volume 0 1 := by
  have hC : Continuous (triangleCoordinate s i) :=
    continuous_iff_continuousAt.mpr fun t => (triangleCoordinate_hasDerivAt s i t).continuousAt
  have hR : ContinuousOn (fun t => triangleSheet s (triangleCoordinate s i t))
      (Icc (0 : ℝ) 1) := fun t ht =>
    ((triangleSheet_continuousAt (triangleCoordinate_bounds hs i ht)).comp
      (f := triangleCoordinate s i) hC.continuousAt).continuousWithinAt
  exact (hR.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)

/-- The same actual three edges have their closed middle-interval upper traces.
The bound is uniform in the integration variable, including all turning-point caps. -/
lemma middleTrianglePeriod_upper_trace (i : Fin 3) {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto (fun s => ∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s i t) * triangleVelocity s i)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (∫ t : ℝ in (0 : ℝ)..1, middleTriangleForm x i t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 8000)
  · filter_upwards [middle_eventually_full hx] with s hs
    exact (triangle_actual_form_integrable hs.1 i).def'.aestronglyMeasurable
  · filter_upwards [middle_eventually_full hx] with s hs
    exact Filter.Eventually.of_forall fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
      rw [norm_mul]
      exact (mul_le_mul (triangleSheet_norm_bound hs (triangleCoordinate_norm hs i ht').le)
        (triangleVelocity_norm hs i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht => middleTriangleForm_upper_trace i hx (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht)

lemma middleTriangleForm_second {x : ℝ} (hx : x ∈ middleClosed) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : middleTriangleForm x 1 t = I * (middleQuadratureBForm x t : ℂ) := by
  have := upper_real_neBot x
  have h1 := cardanoRoot_upper_trace 2 hx
  have h2 := cardanoRoot_upper_trace 1 hx
  have h3 := cardanoRoot_upper_trace 0 hx
  have hA : Tendsto hatSegmentScale (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleGap23 x : ℂ)) := by
    convert h3.sub h2 using 1
    · rfl
    · rw [middleRoot_eq_real 0 x, middleRoot_eq_real 1 x]
      simp [middleGap23, middleR3, middleR2]
  have hU : Tendsto (fun s => hatSegmentPoint s t)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (middlePoint23 x t : ℂ)) := by
    have hh := h2.add (hA.mul_const (t : ℂ))
    convert hh using 1
    · rfl
    · rw [middleRoot_eq_real 1 x]
      simp [middlePoint23, middleR2]
  have hL : Tendsto (fun s => hatSegmentPoint s t - nativeRoot1 s)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 ((middlePoint23 x t - middleR1 x : ℝ) : ℂ)) := by
    convert hU.sub h1 using 1
    · rfl
    · rw [middleRoot_eq_real 2 x]
      simp [middleR1]
  have hr := middle_roots_order_le hx
  have hl : 0 ≤ middlePoint23 x t - middleR1 x := by
    dsimp [middlePoint23, middleGap23, middleR1, middleR2, middleR3]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) ht.1]
  have hS := (Complex.continuousAt_sqrt (Or.inl (show
    0 ≤ (((middlePoint23 x t - middleR1 x : ℝ) : ℂ)).re by simpa using hl))).tendsto.comp hL
  have hC : Tendsto (fun _ : ℂ => I / ((Real.sqrt 3 : ℝ) : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (I / ((Real.sqrt 3 : ℝ) : ℂ))) :=
    tendsto_const_nhds
  have hq : Tendsto (fun _ : ℂ => (segmentWeight t : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (segmentWeight t : ℂ)) := tendsto_const_nhds
  have hh := ((((hC.mul hA).mul hq).mul hS).mul hA)
  have htarget : I / ((Real.sqrt 3 : ℝ) : ℂ) * (middleGap23 x : ℂ) *
      (segmentWeight t : ℂ) * sqrt ((middlePoint23 x t - middleR1 x : ℝ) : ℂ) *
      (middleGap23 x : ℂ) = I * (middleQuadratureBForm x t : ℂ) := by
    rw [middle_sqrt_real hl]
    unfold middleQuadratureBForm
    push_cast
    ring
  rw [htarget] at hh
  have hevent : ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (x : ℂ),
      triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1 =
        hatSegmentRoot s t * hatSegmentScale s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [triangleCoordinate_second, triangleVelocity_second, triangleSheet_on_hatSegment hs ht]
  have htrue : Tendsto (fun s => triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (I * (middleQuadratureBForm x t : ℂ))) :=
    hh.congr' (hevent.mono fun s hs => hs.symm)
  exact tendsto_nhds_unique (middleTriangleForm_upper_trace 1 hx ht) htrue

lemma middleTriangleSecond_integral {x : ℝ} (hx : x ∈ middleClosed) :
    (∫ t : ℝ in (0 : ℝ)..1, middleTriangleForm x 1 t) = I * (middleQuadratureB x : ℂ) / 2 := by
  have he : (∫ t : ℝ in (0 : ℝ)..1, middleTriangleForm x 1 t) =
      ∫ t : ℝ in (0 : ℝ)..1, I * (middleQuadratureBForm x t : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact middleTriangleForm_second hx (by simpa using ht)
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  unfold middleQuadratureB
  push_cast
  ring

/-- The actual complementary period upper trace, even when its totalized real
contour crosses a root, is supplied by the genuine calibrated cut expression. -/
theorem actualHatPeriod_upper_middle_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto actualHatPeriod (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (middleHatTrace x)) := by
  have hh := (middleTrianglePeriod_upper_trace 1 hx).const_mul (-2 : ℂ)
  rw [middleTriangleSecond_integral hx] at hh
  have he : (-2 : ℂ) * (I * (middleQuadratureB x : ℂ) / 2) = middleHatTrace x := by
    unfold middleHatTrace
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [middle_eventually_full hx] with s hs
  have heq := triangle_second_period hs.1
  rw [← actualHatPeriod_eq_hatSegment hs] at heq
  linear_combination -(2 : ℂ) * heq

def middleReflection (x : ℝ) : ℝ := -4 / 3 - x
lemma middleReflection_mem {x : ℝ} (hx : x ∈ middleClosed) :
    middleReflection x ∈ middleClosed := by
  change -4 / 3 ≤ -4 / 3 - x ∧ -4 / 3 - x ≤ 0
  constructor <;> linarith [hx.1, hx.2]
lemma periodReflection_upper_real (x : ℝ) :
    Tendsto periodReflection (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] (middleReflection x : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous periodReflection := by unfold periodReflection; fun_prop
    simpa [periodReflection, middleReflection] using
      (hc.continuousAt (x := (x : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rwa [periodReflection_im]

lemma middle_roots_reflection {x : ℝ} (hx : x ∈ middleClosed) :
    middleR1 (middleReflection x) = -2 - middleR3 x ∧
      middleR2 (middleReflection x) = -2 - middleR2 x ∧
        middleR3 (middleReflection x) = -2 - middleR1 x := by
  have := upper_real_neBot x
  have hΦ := periodReflection_upper_real x
  have hxΦ := middleReflection_mem hx
  have h1 := (cardanoRoot_upper_trace 2 hxΦ).comp hΦ
  have h2 := (cardanoRoot_upper_trace 1 hxΦ).comp hΦ
  have h3 := (cardanoRoot_upper_trace 0 hxΦ).comp hΦ
  have hs (k : Fin 3) : Tendsto (fun s => -2 - star (cardanoRoot k s))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-2 - star (middleRoot k x))) :=
    tendsto_const_nhds.sub ((continuous_star.tendsto _).comp (cardanoRoot_upper_trace k hx))
  have hc1 : Tendsto (fun s => nativeRoot1 (periodReflection s))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-2 - star (middleRoot 0 x))) := by
    apply (hs 0).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (reflected_root1 hs).symm
  have hc2 : Tendsto (fun s => nativeRoot2 (periodReflection s))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-2 - star (middleRoot 1 x))) := by
    apply (hs 1).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (reflected_root2 hs).symm
  have hc3 : Tendsto (fun s => nativeRoot3 (periodReflection s))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-2 - star (middleRoot 2 x))) := by
    apply (hs 2).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (reflected_root3 hs).symm
  have he1 := congrArg Complex.re (tendsto_nhds_unique h1 hc1)
  have he2 := congrArg Complex.re (tendsto_nhds_unique h2 hc2)
  have he3 := congrArg Complex.re (tendsto_nhds_unique h3 hc3)
  simpa [middleR1, middleR2, middleR3] using And.intro he1 (And.intro he2 he3)

lemma middleQuadrature_reflection {x : ℝ} (hx : x ∈ middleClosed) :
    middleQuadratureB (middleReflection x) = middleQuadratureA x := by
  have hr := middle_roots_reflection hx
  have he (t : ℝ) : middleQuadratureBForm (middleReflection x) t =
      middleQuadratureAForm x (1 - t) := by
    simp only [middleQuadratureBForm, middleQuadratureAForm, middlePoint23,
      middlePoint12, middleGap23, middleGap12]
    rw [hr.1, hr.2.1, hr.2.2, segmentWeight_reflect]
    rw [show (-2 - middleR1 x) - (-2 - middleR2 x) = middleR2 x - middleR1 x by ring]
    congr 2
    ring
  unfold middleQuadratureB middleQuadratureA
  simp_rw [he]
  congr 1
  simpa only [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (middleQuadratureAForm x)
      (a := (0 : ℝ)) (b := 1) 1

lemma originalJ_upper_middle_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto positiveNote9Period (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (positiveNote9Period (x : ℂ))) := by
  have hxC : (x : ℂ) ∈ originalClosedDomain := by
    refine ⟨by simp, ?_⟩
    rw [norm_real, Real.norm_eq_abs]
    have hh : |x| ≤ 4 / 3 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hh.trans (by norm_num)
  have hi : Tendsto (id : ℂ → ℂ) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝[originalClosedDomain] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨nhdsWithin_le_nhds, (middle_eventually_full hx).mono originalOpen_subset_closed⟩
  exact (originalJ_continuousOn_closed _ hxC).tendsto.comp hi

/-- Both positive quadratures refer to the actual original J and Jhat.
The reflected eight-piece cycle supplies the real part; no arbitrary PF coefficient is fitted. -/
theorem originalJ_middle_quadratures {x : ℝ} (hx : x ∈ middleClosed) :
    positiveNote9Period (x : ℂ) = -(middleQuadratureA x : ℂ) - I * (middleQuadratureB x : ℂ) := by
  have := upper_real_neBot x
  have hH := actualHatPeriod_upper_middle_trace hx
  have hJ := originalJ_upper_middle_trace hx
  have hΦ := (actualHatPeriod_upper_middle_trace (middleReflection_mem hx)).comp
    (periodReflection_upper_real x)
  have hS : Tendsto (fun s => -I * star (actualHatPeriod (periodReflection s)))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (-I * star (middleHatTrace (middleReflection x)))) :=
    ((continuous_star.tendsto _).comp hΦ).const_mul (-I)
  have hevent : ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (x : ℂ),
      actualHatPeriod s - positiveNote9Period s =
        -I * star (actualHatPeriod (periodReflection s)) := by
    filter_upwards [middle_eventually_full hx,
      (periodReflection_upper_real x).eventually (middle_eventually_full (middleReflection_mem hx))]
      with s hs hsΦ
    exact originalHat_static_reflection ⟨hs, hsΦ⟩
  have heq := tendsto_nhds_unique (hH.sub hJ) (hS.congr' (hevent.mono fun s hs => hs.symm))
  rw [middleHatTrace, middleHatTrace, middleQuadrature_reflection hx] at heq
  simp only [star_mul, star_neg, Complex.star_def, conj_I, conj_ofReal] at heq
  linear_combination -heq + (middleQuadratureA x : ℂ) * I_sq

lemma middleQuadrature_positive {x : ℝ} (hx : x ∈ middleOpen) :
    0 < middleQuadratureA x ∧ 0 < middleQuadratureB x := by
  have hr := middle_roots_order hx
  have hA : 0 < middleGap12 x := sub_pos.mpr hr.1
  have hB : 0 < middleGap23 x := sub_pos.mpr hr.2
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hq : 0 < segmentWeight (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hApoint : 0 < middleR3 x - middlePoint12 x (1 / 2) := by
    dsimp [middlePoint12, middleGap12]
    change (middleRoot 2 x).re < (middleRoot 1 x).re ∧
      (middleRoot 1 x).re < (middleRoot 0 x).re at hr
    dsimp [middleR1, middleR2, middleR3]
    linarith [hr.1, hr.2]
  have hBpoint : 0 < middlePoint23 x (1 / 2) - middleR1 x := by
    dsimp [middlePoint23, middleGap23, middleR1, middleR2, middleR3]
    linarith [hr.1, hr.2]
  constructor
  · apply mul_pos (by norm_num : (0 : ℝ) < 2)
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · exact (middleQuadrature_forms_continuous.1.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    · intro t _ht
      unfold middleQuadratureAForm segmentWeight
      positivity
    · refine ⟨1 / 2, by norm_num, ?_⟩
      exact mul_pos (mul_pos (div_pos (sq_pos_of_pos hA) h3) hq)
        (Real.sqrt_pos.mpr hApoint)
  · apply mul_pos (by norm_num : (0 : ℝ) < 2)
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · exact (middleQuadrature_forms_continuous.2.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    · intro t _ht
      unfold middleQuadratureBForm segmentWeight
      positivity
    · refine ⟨1 / 2, by norm_num, ?_⟩
      exact mul_pos (mul_pos (div_pos (sq_pos_of_pos hB) h3) hq)
        (Real.sqrt_pos.mpr hBpoint)

lemma middle_mem_originalClosed {x : ℝ} (hx : x ∈ middleClosed) :
    (x : ℂ) ∈ originalClosedDomain := by
  refine ⟨by simp, ?_⟩
  rw [norm_real, Real.norm_eq_abs]
  have hh : |x| ≤ 4 / 3 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact hh.trans (by norm_num)

lemma middleSchwarz_upper_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto originalSchwarzMap (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleSchwarzBoundary x)) :=
  (actualHatPeriod_upper_middle_trace hx).div (originalJ_upper_middle_trace hx)
    (originalJ_ne_zero_closed (middle_mem_originalClosed hx))

lemma middleSchwarz_continuousOn : ContinuousOn middleSchwarzBoundary middleClosed := by
  have hH : Continuous middleHatTrace :=
    (Complex.continuous_ofReal.comp middleQuadratureB_continuous).const_mul (-I)
  have hJ : ContinuousOn (fun x : ℝ => positiveNote9Period (x : ℂ)) middleClosed :=
    originalJ_continuousOn_closed.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => middle_mem_originalClosed hx)
  exact hH.continuousOn.div hJ
    (fun _ hx => originalJ_ne_zero_closed (middle_mem_originalClosed hx))

lemma originalSchwarz_zero_upper_limit :
    Tendsto originalSchwarzMap (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
  have hid : Tendsto (id : ℂ → ℂ) (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hh := originalSchwarz_zero_normalized_upper.mul hid
  have hc : Tendsto (fun s : ℂ => originalSchwarzMap s / s * s)
      (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [mul_zero, id_eq] using hh
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  exact div_mul_cancel₀ _ hn

lemma middleSchwarz_endpoints :
    middleSchwarzBoundary (-4 / 3) = 1 ∧ middleSchwarzBoundary 0 = 0 := by
  constructor
  · have := upper_real_neBot (-4 / 3)
    have hx : (-4 / 3 : ℝ) ∈ middleClosed := by norm_num [middleClosed]
    have hc : Tendsto originalSchwarzMap
        (𝓝[{s : ℂ | 0 < s.im}] ((-4 / 3 : ℝ) : ℂ)) (𝓝 (1 : ℂ)) := by
      convert originalSchwarz_minus_upper_limit using 1
      norm_num
    exact tendsto_nhds_unique (middleSchwarz_upper_trace hx) hc
  · have := upper_real_neBot 0
    have hx : (0 : ℝ) ∈ middleClosed := by norm_num [middleClosed]
    have hh := middleSchwarz_upper_trace hx
    rw [ofReal_zero] at hh
    exact tendsto_nhds_unique hh originalSchwarz_zero_upper_limit

lemma middleSchwarz_parts {x : ℝ} (hx : x ∈ middleClosed) :
    (middleSchwarzBoundary x).re = middleQuadratureB x ^ 2 /
      (middleQuadratureA x ^ 2 + middleQuadratureB x ^ 2) ∧
    (middleSchwarzBoundary x).im = middleQuadratureA x * middleQuadratureB x /
      (middleQuadratureA x ^ 2 + middleQuadratureB x ^ 2) := by
  rw [middleSchwarzBoundary, middleHatTrace, originalJ_middle_quadratures hx]
  constructor <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

lemma middleSchwarz_open_parts {x : ℝ} (hx : x ∈ middleOpen) :
    0 < (middleSchwarzBoundary x).re ∧ (middleSchwarzBoundary x).re < 1 ∧
      0 < (middleSchwarzBoundary x).im := by
  have hp := middleQuadrature_positive hx
  have hD : 0 < middleQuadratureA x ^ 2 + middleQuadratureB x ^ 2 := by
    nlinarith [sq_pos_of_pos hp.1, sq_nonneg (middleQuadratureB x)]
  have hr := middleSchwarz_parts ⟨hx.1.le, hx.2.le⟩
  rw [hr.1, hr.2]
  refine ⟨div_pos (sq_pos_of_pos hp.2) hD, ?_, div_pos (mul_pos hp.1 hp.2) hD⟩
  rw [div_lt_one hD]
  nlinarith [sq_pos_of_pos hp.1]

def middleUpperSemicircle : Set ℂ := {z | ‖z - (1 / 2 : ℂ)‖ = 1 / 2 ∧ 0 ≤ z.im}

lemma middleSchwarz_open_circle {x : ℝ} (hx : x ∈ middleOpen) :
    ‖middleSchwarzBoundary x - (1 / 2 : ℂ)‖ = 1 / 2 := by
  have hp := middleQuadrature_positive hx
  have hD : middleQuadratureA x ^ 2 + middleQuadratureB x ^ 2 ≠ 0 :=
    ne_of_gt (by nlinarith [sq_pos_of_pos hp.1, sq_nonneg (middleQuadratureB x)])
  have hr := middleSchwarz_parts ⟨hx.1.le, hx.2.le⟩
  have hn : ‖middleSchwarzBoundary x - (1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    rw [sub_re, sub_im, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      show (1 / 2 : ℂ).im = 0 by norm_num, sub_zero, hr.1, hr.2]
    field_simp [hD]
    ring
  nlinarith [norm_nonneg (middleSchwarzBoundary x - (1 / 2 : ℂ))]

lemma middleSchwarz_mem_circle {x : ℝ} (hx : x ∈ middleClosed) :
    middleSchwarzBoundary x ∈ middleUpperSemicircle := by
  by_cases h0 : x = 0
  · subst x
    rw [middleSchwarz_endpoints.2]
    norm_num [middleUpperSemicircle]
  · by_cases hm : x = -4 / 3
    · subst x
      rw [middleSchwarz_endpoints.1]
      norm_num [middleUpperSemicircle]
    · have hx' : x ∈ middleOpen :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hm), lt_of_le_of_ne hx.2 h0⟩
      exact ⟨middleSchwarz_open_circle hx', (middleSchwarz_open_parts hx').2.2.le⟩

lemma middleQuadrature_nonnegative (x : ℝ) :
    0 ≤ middleQuadratureA x ∧ 0 ≤ middleQuadratureB x := by
  constructor
  · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 1)
    intro t
    unfold middleQuadratureAForm segmentWeight
    positivity
  · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 1)
    intro t
    unfold middleQuadratureBForm segmentWeight
    positivity

def originalSchwarzKernel (s : ℂ) : ℂ :=
  -24 * (Real.pi : ℂ) * I / (5 * positiveNote9Period s ^ 2)
def middleSchwarzKernel (x : ℝ) : ℂ := originalSchwarzKernel (x : ℂ)

lemma originalSchwarzKernel_analytic {s : ℂ} (hs : s ∈ note9FullDomain) :
    AnalyticAt ℂ originalSchwarzKernel s :=
  analyticAt_const.div (analyticAt_const.mul ((originalJ_analytic s hs).pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (originalJ_ne_zero hs)))

lemma middleSchwarzKernel_continuousOn : ContinuousOn middleSchwarzKernel middleClosed := by
  have hJ : ContinuousOn (fun x : ℝ => positiveNote9Period (x : ℂ)) middleClosed :=
    originalJ_continuousOn_closed.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => middle_mem_originalClosed hx)
  exact continuousOn_const.div (continuousOn_const.mul (hJ.pow 2))
    (fun _ hx => mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (originalJ_ne_zero_closed (middle_mem_originalClosed hx))))

lemma originalSchwarzKernel_norm_bound {s : ℂ} (hs : s ∈ note9FullDomain) :
    ‖originalSchwarzKernel s‖ ≤ 100000 * (Real.pi + 1) := by
  have hn := originalJ_norm_lower hs
  have hp : 0 < 5 * ‖positiveNote9Period s‖ ^ 2 := by positivity
  have he : ‖originalSchwarzKernel s‖ = 24 * Real.pi / (5 * ‖positiveNote9Period s‖ ^ 2) := by
    simp [originalSchwarzKernel, norm_pow,
      abs_of_pos Real.pi_pos]
  rw [he, div_le_iff₀ hp]
  have hl : (5 : ℝ) * (1 / 32) ^ 2 ≤ 5 * ‖positiveNote9Period s‖ ^ 2 := by
    nlinarith [norm_nonneg (positiveNote9Period s)]
  nlinarith [mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 100000 * (Real.pi + 1)), Real.pi_pos]

lemma middleVertical_upper (x : ℝ) :
    Tendsto (fun e : ℝ => (x : ℂ) + I * (e : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun e : ℝ => (x : ℂ) + I * (e : ℂ)) := by fun_prop
    simpa only [ofReal_zero, mul_zero, add_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e he
    simpa using he

lemma horizontal_middle_mem {x e : ℝ} (hx : x ∈ middleClosed) (he0 : 0 < e)
    (he1 : e < 1) : (x : ℂ) + I * (e : ℂ) ∈ note9FullDomain := by
  refine ⟨by simpa using he0, ?_⟩
  have hxN : ‖(x : ℂ)‖ ≤ 4 / 3 := by
    rw [norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [norm_real, Real.norm_eq_abs] at hxN
  have hn := norm_add_le (x : ℂ) (I * (e : ℂ))
  simp only [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos he0, one_mul] at hn
  linarith

lemma horizontal_middle_hasDerivAt {a b e : ℝ} (ha : a ∈ middleClosed) (hb : b ∈ middleClosed)
    (he0 : 0 < e) (he1 : e < 1) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivAt (fun t : ℝ => originalSchwarzMap ((t : ℂ) + I * (e : ℂ)))
      (originalSchwarzKernel ((x : ℂ) + I * (e : ℂ))) x := by
  have hxC : x ∈ middleClosed := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hh := (originalSchwarz_hasDerivAt (horizontal_middle_mem hxC he0 he1)).comp
    (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (I * (e : ℂ)))
  simpa only [Function.comp_def, one_mul, mul_one, id_eq, originalSchwarzKernel] using
    hh.comp_ofReal

lemma horizontal_middle_FTC {a b e : ℝ} (ha : a ∈ middleClosed) (hb : b ∈ middleClosed)
    (hab : a ≤ b) (he0 : 0 < e) (he1 : e < 1) :
    (∫ x : ℝ in a..b, originalSchwarzKernel ((x : ℂ) + I * (e : ℂ))) =
      originalSchwarzMap ((b : ℂ) + I * (e : ℂ)) -
        originalSchwarzMap ((a : ℂ) + I * (e : ℂ)) := by
  have hc : ContinuousOn (fun x : ℝ => originalSchwarzKernel ((x : ℂ) + I * (e : ℂ)))
      (Icc a b) := fun x hx =>
    ((originalSchwarzKernel_analytic
      (horizontal_middle_mem ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ he0 he1)).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + I * (e : ℂ)) (by fun_prop)).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => horizontal_middle_hasDerivAt ha hb he0 he1
      (by simpa only [uIcc_of_le hab] using hx))
    (hc.intervalIntegrable_of_Icc hab)

lemma middleSchwarzKernel_upper_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto (fun e : ℝ => originalSchwarzKernel ((x : ℂ) + I * (e : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (middleSchwarzKernel x)) := by
  have hJ := (originalJ_upper_middle_trace hx).comp (middleVertical_upper x)
  have hC : Tendsto (fun _ : ℝ => -24 * (Real.pi : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-24 * (Real.pi : ℂ) * I)) := tendsto_const_nhds
  exact hC.div ((hJ.pow 2).const_mul (5 : ℂ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2
      (originalJ_ne_zero_closed (middle_mem_originalClosed hx))))

/-- The boundary integral identity is obtained by a real horizontal FTC on
ordinary upper parameters, followed by a genuinely dominated boundary limit. -/
theorem middleSchwarz_boundary_FTC {a b : ℝ} (ha : a ∈ middleClosed) (hb : b ∈ middleClosed)
    (hab : a ≤ b) :
    middleSchwarzBoundary b - middleSchwarzBoundary a =
      ∫ x : ℝ in a..b, middleSchwarzKernel x := by
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with e he he'
    exact ⟨he, he'⟩
  have hIntegral : Tendsto
      (fun e : ℝ => ∫ x : ℝ in a..b, originalSchwarzKernel ((x : ℂ) + I * (e : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ in a..b, middleSchwarzKernel x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => 100000 * (Real.pi + 1))
    · filter_upwards [hevent] with e he
      have hc : ContinuousOn (fun x : ℝ => originalSchwarzKernel ((x : ℂ) + I * (e : ℂ)))
          (Icc a b) := fun x hx =>
        ((originalSchwarzKernel_analytic
          (horizontal_middle_mem ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ he.1 he.2)).continuousAt.comp
            (f := fun x : ℝ => (x : ℂ) + I * (e : ℂ)) (by fun_prop)).continuousWithinAt
      exact (hc.intervalIntegrable_of_Icc hab).def'.aestronglyMeasurable
    · filter_upwards [hevent] with e he
      exact Filter.Eventually.of_forall fun x hx => originalSchwarzKernel_norm_bound
        (horizontal_middle_mem (by
          have ht : x ∈ Icc a b := by
            simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hx
          exact ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩) he.1 he.2)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun x hx => middleSchwarzKernel_upper_trace (by
        have ht : x ∈ Icc a b := by
          simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hx
        exact ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
  have hEnds := ((middleSchwarz_upper_trace hb).comp (middleVertical_upper b)).sub
    ((middleSchwarz_upper_trace ha).comp (middleVertical_upper a))
  have hh : Tendsto
      (fun e : ℝ => ∫ x : ℝ in a..b, originalSchwarzKernel ((x : ℂ) + I * (e : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (middleSchwarzBoundary b - middleSchwarzBoundary a)) := by
    apply hEnds.congr'
    filter_upwards [hevent] with e he
    exact (horizontal_middle_FTC ha hb hab he.1 he.2).symm
  exact tendsto_nhds_unique hh hIntegral

lemma middleSchwarzKernel_re_formula {x : ℝ} (hx : x ∈ middleClosed) :
    (middleSchwarzKernel x).re =
      (-24 * Real.pi) * (10 * middleQuadratureA x * middleQuadratureB x) /
        normSq (5 * positiveNote9Period (x : ℂ) ^ 2) := by
  have hD : (5 * positiveNote9Period (x : ℂ) ^ 2).im =
      10 * middleQuadratureA x * middleQuadratureB x := by
    rw [originalJ_middle_quadratures hx]
    simp [pow_two, Complex.mul_im, Complex.mul_re]
    ring
  have hnr : (-24 * (Real.pi : ℂ) * I).re = 0 := by simp
  have hni : (-24 * (Real.pi : ℂ) * I).im = -24 * Real.pi := by simp
  rw [middleSchwarzKernel, originalSchwarzKernel, Complex.div_re,
    hnr, hni, zero_mul, zero_div, zero_add, hD]

lemma middleSchwarzKernel_re_nonpos {x : ℝ} (hx : x ∈ middleClosed) :
    (middleSchwarzKernel x).re ≤ 0 := by
  rw [middleSchwarzKernel_re_formula hx]
  have hAB := middleQuadrature_nonnegative x
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos])
      (mul_nonneg (mul_nonneg (by norm_num) hAB.1) hAB.2)
  · exact normSq_nonneg _

lemma middleSchwarzKernel_re_neg {x : ℝ} (hx : x ∈ middleOpen) :
    (middleSchwarzKernel x).re < 0 := by
  have hxC : x ∈ middleClosed := ⟨hx.1.le, hx.2.le⟩
  rw [middleSchwarzKernel_re_formula hxC]
  have hAB := middleQuadrature_positive hx
  have hN : 5 * positiveNote9Period (x : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (originalJ_ne_zero_closed (middle_mem_originalClosed hxC)))
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos])
    (mul_pos (mul_pos (by norm_num) hAB.1) hAB.2)) (normSq_pos.mpr hN)

/-- Strict reversal is a theorem of the actual boundary derivative and FTC,
not an injectivity premise or a drawing of the target circle. -/
theorem middleSchwarz_strictAntiOn :
    StrictAntiOn (fun x => (middleSchwarzBoundary x).re) middleClosed := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ middleClosed := fun x hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hc : ContinuousOn (fun x => -(middleSchwarzKernel x).re) (Icc a b) :=
    (Complex.continuous_re.comp_continuousOn (middleSchwarzKernel_continuousOn.mono hsub)).neg
  have hp : 0 < ∫ x : ℝ in a..b, -(middleSchwarzKernel x).re := by
    apply intervalIntegral.integral_pos hab hc
    · intro x hx
      exact neg_nonneg.mpr (middleSchwarzKernel_re_nonpos (hsub (Ioc_subset_Icc_self hx)))
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply neg_pos.mpr
      apply middleSchwarzKernel_re_neg
      exact ⟨by linarith [ha.1], by linarith [hb.2]⟩
  rw [intervalIntegral.integral_neg] at hp
  have hInt : IntervalIntegrable middleSchwarzKernel volume a b :=
    (middleSchwarzKernel_continuousOn.mono hsub).intervalIntegrable_of_Icc hab.le
  have hf := congrArg Complex.re (middleSchwarz_boundary_FTC ha hb hab.le)
  have hRe : (∫ x : ℝ in a..b, middleSchwarzKernel x).re =
      ∫ x : ℝ in a..b, (middleSchwarzKernel x).re :=
    (intervalIntegral.intervalIntegral_re hInt).symm
  rw [sub_re, hRe] at hf
  linarith

theorem middleSchwarz_injOn : Set.InjOn middleSchwarzBoundary middleClosed := by
  intro a ha b hb he
  exact middleSchwarz_strictAntiOn.injOn ha hb (congrArg Complex.re he)

lemma semicircle_square {z : ℂ} (hz : z ∈ middleUpperSemicircle) :
    (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1 / 4 := by
  calc
    _ = normSq (z - (1 / 2 : ℂ)) := by
      rw [normSq_apply, sub_re, sub_im]
      norm_num
      ring
    _ = ‖z - (1 / 2 : ℂ)‖ ^ 2 := normSq_eq_norm_sq _
    _ = 1 / 4 := by rw [hz.1]; norm_num

/-- The entire closed middle edge is exactly one upper semicircle, in the
original normalization 0↔1. The other two boundary arcs are not used. -/
theorem middleSchwarz_image : middleSchwarzBoundary '' middleClosed = middleUpperSemicircle := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact middleSchwarz_mem_circle hx
  · intro hz
    have hsq := semicircle_square hz
    have hr : 0 ≤ z.re ∧ z.re ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg z.im]
    have hc : ContinuousOn (fun x => (middleSchwarzBoundary x).re)
        (Icc (-4 / 3 : ℝ) 0) :=
      Complex.continuous_re.comp_continuousOn middleSchwarz_continuousOn
    have hzR : z.re ∈ Icc (middleSchwarzBoundary 0).re (middleSchwarzBoundary (-4 / 3)).re := by
      rw [middleSchwarz_endpoints.1, middleSchwarz_endpoints.2]
      simpa using hr
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (by norm_num : (-4 / 3 : ℝ) ≤ 0) hc hzR
    refine ⟨x, hx, ?_⟩
    change (middleSchwarzBoundary x).re = z.re at he
    have hK := middleSchwarz_mem_circle hx
    have hsqK := semicircle_square hK
    have hi : (middleSchwarzBoundary x).im = z.im := by
      rw [he] at hsqK
      nlinarith [hz.2, hK.2]
    exact Complex.ext he hi

theorem middleSchwarz_bijOn :
    Set.BijOn middleSchwarzBoundary middleClosed middleUpperSemicircle :=
  ⟨fun _ hx => middleSchwarz_mem_circle hx, middleSchwarz_injOn,
    fun z hz => by rw [← middleSchwarz_image] at hz; exact hz⟩

end WP.Analysis.PainleveSchwarzMiddle
