import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactReturnDefect

/-! Original-s near-zero predictor geometry on the positive Note 9 lift. -/
noncomputable section
namespace WP.Analysis.PainleveNearZeroReturn
open Complex Set Filter Metric MeasureTheory
open PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain
open PainleveOriginalContour PainleveNativeLowerContour
open scoped Topology

/-- Normal phase/parameter conditions only; no trajectory or predictor estimate is a field. -/
def NearZeroInitial (η : ℝ) (s x : ℂ) : Prop :=
  0 < ‖s‖ ∧ ‖s‖ ≤ η ∧ |s.re| ≤ s.im ∧ 1 ≤ ‖x‖ ∧ x.im < 0 ∧
    |x.re| ≤ (1 / 1000 : ℝ) * (-x.im) ∧ 1 < ‖x‖ * ‖s‖

def nearZeroPredictor (i : Fin 7) (s x : ℂ) (t : ℝ) : ℂ :=
  s - 2 * positivePartialJ i s t / x

lemma critical_zero_partial_all {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    positivePartialJ 3 0 t = criticalI0 + criticalG t - criticalPhi0 := by
  have hc : ContinuousOn (fun u => criticalVelocity * criticalReferenceRoot 0 u)
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (fun u hu => (critical_zero_root_continuousAt hu).continuousWithinAt)
  have hInt : (∫ u : ℝ in (0 : ℝ)..t, criticalVelocity * criticalReferenceRoot 0 u) =
      criticalG t - criticalG 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun u hu => (criticalG_hasDerivAt ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun u hu => criticalG_hasDerivAt ⟨hu.1.le, hu.2.le.trans ht.2⟩)
    exact (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hpart : positivePartialJ 3 0 t = positivePartialJ 3 0 0 +
      ∫ u : ℝ in (0 : ℝ)..t, criticalVelocity * criticalReferenceRoot 0 u := by
    have he : (fun u => positiveStaticForm false 3 0 u) =
        fun u => criticalVelocity * criticalReferenceRoot 0 u := by
      funext u
      simp only [positiveStaticForm, Bool.false_eq_true, ite_false]
      rw [← criticalReferenceRoot_original, ← criticalVelocity_original]
      ring
    unfold positivePartialJ positiveLongPartial longPiecePartial
    rw [he, intervalIntegral.integral_same]
    ring
  rw [hpart, hInt]
  have h0 := critical_initial_partial_identity
  change positivePartialJ 3 0 0 = criticalI0 + criticalG 0 - criticalPhi0 at h0
  rw [h0]
  ring

lemma critical_ell_coordinate_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    ‖criticalCoordinate t‖ ^ 2 ≤ 2 / 9 := by
  rw [criticalCoordinate_norm_sq]
  have ha : -(1 / 3 : ℝ) ≤ criticalA t ∧ criticalA t ≤ 1 / 3 := by
    dsimp [criticalA]
    constructor <;> linarith [ht.1, ht.2]
  nlinarith [mul_nonneg (by linarith [ha.1] : 0 ≤ criticalA t + 1 / 3)
    (by linarith [ha.2] : 0 ≤ 1 / 3 - criticalA t)]

lemma critical_zero_partial_ell_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    -4 < (positivePartialJ 3 0 t).re ∧ (positivePartialJ 3 0 t).re < -17 / 10 ∧
      |(positivePartialJ 3 0 t).im| < 21 / 10 := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hE : ‖criticalG t - criticalPhi0‖ ≤ 2 / 3 :=
    (criticalG_quadratic_bound ht1).trans (by nlinarith [critical_ell_coordinate_bound ht])
  have hRe := abs_le.mp ((Complex.abs_re_le_norm (criticalG t - criticalPhi0)).trans hE)
  have hIm := abs_le.mp ((Complex.abs_im_le_norm (criticalG t - criticalPhi0)).trans hE)
  simp only [Complex.sub_re] at hRe
  simp only [Complex.sub_im] at hIm
  rw [critical_zero_partial_all ht1, criticalI0_value]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.add_im,
    Complex.sub_im, Complex.div_ofNat_im]
  norm_num [Complex.mul_re, Complex.mul_im]
  refine ⟨by linarith, by linarith, ?_⟩
  apply abs_lt.mpr
  constructor <;> nlinarith

lemma critical_static_root_zero_bound {s : ℂ} (hs : 0 < ‖s‖) (hsector : ‖s‖ ≤ 2 * s.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖criticalReferenceRoot s t - criticalReferenceRoot 0 t‖ ≤ 4 * Real.sqrt ‖s‖ := by
  have hq : ‖prefixRootFactor (0 / criticalReferenceRoot s t ^ 2) - 1‖ ≤ 1 / 4 := by
    norm_num [prefixRootFactor_zero]
  have hh := criticalAnchoredRoot_zero_neighbour hs hsector ht hq
  simp only [criticalAnchoredRoot, prefixAnchoredRoot_zero, add_zero] at hh
  apply hh.trans
  have hw := criticalWeight_pos (t := t) hs
  apply (div_le_iff₀ hw).mpr
  have hws := criticalWeight_sq (t := t) hs
  have hsS := Real.sq_sqrt hs.le
  have hsp := Real.sqrt_pos.mpr hs
  have hl : Real.sqrt ‖s‖ ≤ criticalWeight ‖s‖ t := by
    nlinarith [sq_nonneg ‖criticalCoordinate t‖]
  nlinarith [mul_le_mul_of_nonneg_left hl hsp.le]


lemma complex_cone_norm {z : ℂ} (hz : |z.re| ≤ z.im) : ‖z‖ ≤ 2 * z.im := by
  have hi : 0 ≤ z.im := (abs_nonneg z.re).trans hz
  have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa only [Complex.normSq_apply, ← pow_two] using Complex.sq_norm z
  have hr : z.re ^ 2 ≤ z.im ^ 2 := by
    nlinarith [sq_abs z.re, mul_le_mul hz hz (abs_nonneg z.re) hi]
  nlinarith [norm_nonneg z]

lemma NearZeroInitial.parameter {η : ℝ} {s x : ℂ} (hs : NearZeroInitial η s x) :
    0 < s.im ∧ ‖s‖ ≤ 2 * s.im := by
  have hh := complex_cone_norm hs.2.2.1
  exact ⟨by linarith [hs.1], hh⟩

lemma NearZeroInitial.inverse_phase {η : ℝ} {s x : ℂ} (hs : NearZeroInitial η s x) :
    0 < (x⁻¹).im ∧ |(x⁻¹).re| ≤ (1 / 1000 : ℝ) * (x⁻¹).im := by
  obtain ⟨_, _, _, hx, him, hphase, _⟩ := hs
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
  have hsq : 0 < normSq x := normSq_pos.mpr hx0
  constructor
  · rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr him) hsq
  · rw [Complex.inv_re, Complex.inv_im, abs_div, abs_of_pos hsq]
    exact (div_le_div_of_nonneg_right hphase hsq.le).trans_eq (by ring)

set_option maxHeartbeats 800000 in
-- Quantitative half-plane and modulus margins are derived, not assumed.
lemma scalar_predictor_cone {s j e : ℂ} (hs : |s.re| ≤ s.im)
    (he : 0 < e.im) (heR : |e.re| ≤ (1 / 1000 : ℝ) * e.im)
    (hjlo : -5 ≤ j.re) (hjhi : j.re ≤ -3 / 2) (hjim : |j.im| ≤ 5 / 2) :
    ‖s‖ / 2 + ‖e‖ ≤ (s - 2 * j * e).im ∧
    ‖s - 2 * j * e‖ ≤ 2 * (s - 2 * j * e).im ∧
    ‖s - 2 * j * e‖ ≤ ‖s‖ + 20 * ‖e‖ := by
  have hsI : 0 ≤ s.im := (abs_nonneg s.re).trans hs
  have heCone : |e.re| ≤ e.im := heR.trans (by linarith)
  have hsn := complex_cone_norm hs
  have hen := complex_cone_norm heCone
  have hjR : |j.re| ≤ 5 := abs_le.mpr ⟨hjlo, by linarith⟩
  have hp : |j.im * e.re| ≤ (1 / 400 : ℝ) * e.im := by
    rw [abs_mul]
    exact (mul_le_mul hjim heR (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hprod := abs_le.mp hp
  have hI : (299 / 100 : ℝ) * e.im ≤ (-2 * j * e).im := by
    norm_num [Complex.mul_im, Complex.mul_re]
    nlinarith [mul_le_mul_of_nonneg_right hjhi he.le]
  have hR : |(-2 * j * e).re| ≤ (501 / 100 : ℝ) * e.im := by
    have hid : (-2 * j * e).re = -2 * (j.re * e.re - j.im * e.im) := by
      norm_num [Complex.mul_im, Complex.mul_re]
      ring
    rw [hid, abs_mul]
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    rw [abs_mul, abs_mul, abs_of_pos he]
    calc
      _ ≤ 2 * (5 * ((1 / 1000 : ℝ) * e.im) + (5 / 2 : ℝ) * e.im) := by gcongr
      _ = _ := by ring
  have hqI : 0 < (s - 2 * j * e).im := by
    have hid : (s - 2 * j * e).im = s.im + (-2 * j * e).im := by
      norm_num [Complex.sub_im, Complex.mul_im, Complex.mul_re]
      ring
    rw [hid]
    nlinarith
  have hqR : |(s - 2 * j * e).re| ≤ (17 / 10 : ℝ) * (s - 2 * j * e).im := by
    have hid : s - 2 * j * e = s + (-2 * j * e) := by ring
    rw [hid, Complex.add_re, Complex.add_im]
    apply (abs_add_le _ _).trans
    linarith
  have hqSq : (s - 2 * j * e).re ^ 2 ≤
      (17 / 10 : ℝ) ^ 2 * (s - 2 * j * e).im ^ 2 := by
    nlinarith [sq_abs (s - 2 * j * e).re, mul_le_mul hqR hqR
      (abs_nonneg (s - 2 * j * e).re) (by positivity : 0 ≤ (17 / 10 : ℝ) * (s - 2 * j * e).im)]
  have hnorm : ‖s - 2 * j * e‖ ^ 2 =
      (s - 2 * j * e).re ^ 2 + (s - 2 * j * e).im ^ 2 := by
    simpa only [Complex.normSq_apply, ← pow_two] using Complex.sq_norm (s - 2 * j * e)
  refine ⟨?_, ?_, ?_⟩
  · have hid : (s - 2 * j * e).im = s.im + (-2 * j * e).im := by
      norm_num [Complex.sub_im, Complex.mul_im, Complex.mul_re]
      ring
    rw [hid]
    nlinarith
  · nlinarith [norm_nonneg (s - 2 * j * e), sq_nonneg (s - 2 * j * e).im]
  · have hjn : ‖j‖ ≤ 10 := (Complex.norm_le_abs_re_add_abs_im j).trans (by linarith)
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hjn (norm_nonneg e)]


lemma nearZero_partial_three_decomposition (s : ℂ) (t : ℝ) :
    positivePartialJ 3 s t =
      (∫ u : ℝ in (0 : ℝ)..1, positivePieceRoot 0 s u * positivePieceVelocity 0 u) +
      (∫ u : ℝ in (0 : ℝ)..1, positivePieceRoot 1 s u * positivePieceVelocity 1 u) +
      (∫ u : ℝ in (0 : ℝ)..1, positivePieceRoot 2 s u * positivePieceVelocity 2 u) +
      ∫ u : ℝ in (0 : ℝ)..t, positivePieceRoot 3 s u * positivePieceVelocity 3 u := by
  norm_num [positivePartialJ, positiveLongPartial, longPiecePartial, Fin.sum_univ_succ,
    positiveStaticForm]
  ring

set_option maxHeartbeats 800000 in
-- The comparison is uniform through the genuine zero crossing, including both sides.
theorem exists_nearZero_partial_comparison : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 200 ∧
    ∀ s : ℂ, 0 < ‖s‖ → |s.re| ≤ s.im → ‖s‖ ≤ η →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖positivePartialJ 3 s t - positivePartialJ 3 0 t‖ ≤
        2000 * Real.sqrt ‖s‖ := by
  obtain ⟨η, hη, hη1, hroot⟩ := exists_prefix_static_root_lip
  refine ⟨η, hη, hη1, ?_⟩
  intro s hs hsCone hsη t ht
  have hsector := complex_cone_norm hsCone
  have hsIm : 0 < s.im := by linarith
  have hsH : s ∈ note9FullDomain := ⟨hsIm, by linarith⟩
  have hcrit (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖positivePieceRoot 3 s u - positivePieceRoot 3 0 u‖ ≤ 4 * Real.sqrt ‖s‖ := by
    rw [← criticalReferenceRoot_original, ← criticalReferenceRoot_original]
    exact critical_static_root_zero_bound hs hsector hu
  let index : Fin 3 → Fin 7 := ![0, 1, 2]
  have hnoncrit (i : Fin 3) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖positivePieceRoot (index i) s u - positivePieceRoot (index i) 0 u‖ ≤ 20 * ‖s‖ := by
    fin_cases i
    · exact hroot s hsIm.le hsη 0 u hu
    · exact hroot s hsIm.le hsη 1 u hu
    · exact hroot s hsIm.le hsη 2 u hu
  have hcS (i : Fin 7) : ContinuousOn
      (fun u => positivePieceRoot i s u * positivePieceVelocity i u) (Icc (0 : ℝ) 1) :=
    (seven_reference_continuousOn i hsH).mul (seven_velocity_continuous i).continuousOn
  have hc0 (i : Fin 3) : ContinuousOn
      (fun u => positivePieceRoot (index i) 0 u * positivePieceVelocity (index i) u)
      (Icc (0 : ℝ) 1) := by
    fin_cases i
    · exact prefix_zero_form_continuousOn 0
    · exact prefix_zero_form_continuousOn 1
    · exact prefix_zero_form_continuousOn 2
  have hc03 : ContinuousOn (fun u => positivePieceRoot 3 0 u * positivePieceVelocity 3 u)
      (Icc (0 : ℝ) 1) := by
    have hr0 : ContinuousOn (criticalReferenceRoot 0) (Icc (0 : ℝ) 1) :=
      fun _u hu => (critical_zero_root_continuousAt hu).continuousWithinAt
    have hh := hr0.mul (continuousOn_const (c := criticalVelocity))
    convert hh using 1
    funext u
    change _ = criticalReferenceRoot 0 u * criticalVelocity
    rw [criticalReferenceRoot_original, criticalVelocity_original]
  let d (i : Fin 7) (b : ℝ) :=
    (∫ u : ℝ in (0 : ℝ)..b, positivePieceRoot i s u * positivePieceVelocity i u) -
    ∫ u : ℝ in (0 : ℝ)..b, positivePieceRoot i 0 u * positivePieceVelocity i u
  have hdiff (i : Fin 3) : ‖d (index i) 1‖ ≤ 600 * ‖s‖ := by
    dsimp only [d]
    rw [← intervalIntegral.integral_sub
      ((hcS _).intervalIntegrable_of_Icc (by norm_num))
      ((hc0 i).intervalIntegrable_of_Icc (by norm_num))]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => positivePieceRoot (index i) s u * positivePieceVelocity (index i) u -
        positivePieceRoot (index i) 0 u * positivePieceVelocity (index i) u)
      (C := 600 * ‖s‖) (a := (0 : ℝ)) (b := 1) (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
          exact ⟨hu.1.le, hu.2⟩
        rw [← sub_mul, norm_mul]
        exact (mul_le_mul (hnoncrit i u hu') (seven_velocity_norm _ u)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    simpa using hh
  have hd3 : ‖d 3 t‖ ≤ 120 * Real.sqrt ‖s‖ := by
    dsimp only [d]
    rw [← intervalIntegral.integral_sub
      (((hcS 3).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      ((hc03.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => positivePieceRoot 3 s u * positivePieceVelocity 3 u -
        positivePieceRoot 3 0 u * positivePieceVelocity 3 u)
      (C := 120 * Real.sqrt ‖s‖) (a := (0 : ℝ)) (b := t) (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le ht.1] at hu
          exact ⟨hu.1.le, hu.2.trans ht.2⟩
        rw [← sub_mul, norm_mul]
        exact (mul_le_mul (hcrit u hu') (seven_velocity_norm 3 u)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [sub_zero, abs_of_nonneg ht.1] at hh
    exact hh.trans (by nlinarith [ht.2, Real.sqrt_nonneg ‖s‖])
  have hid : positivePartialJ 3 s t - positivePartialJ 3 0 t =
      d 0 1 + d 1 1 + d 2 1 + d 3 t := by
    rw [nearZero_partial_three_decomposition, nearZero_partial_three_decomposition]
    dsimp only [d]
    ring
  rw [hid]
  apply norm_add₄_le.trans
  have h0 : ‖d 0 1‖ ≤ 600 * ‖s‖ := hdiff 0
  have h1 : ‖d 1 1‖ ≤ 600 * ‖s‖ := hdiff 1
  have h2 : ‖d 2 1‖ ≤ 600 * ‖s‖ := hdiff 2
  have hsS := Real.sq_sqrt hs.le
  have hsR := Real.sqrt_nonneg ‖s‖
  have hs1 : ‖s‖ ≤ 1 := hsη.trans (hη1.trans (by norm_num))
  have hsroot : ‖s‖ ≤ Real.sqrt ‖s‖ := by nlinarith
  linarith


def nearZeroRadius : ℝ := min (Classical.choose exists_nearZero_partial_comparison)
  (1 / 1600000000)

lemma nearZeroRadius_pos : 0 < nearZeroRadius :=
  lt_min (Classical.choose_spec exists_nearZero_partial_comparison).1 (by norm_num)

lemma nearZeroRadius_small : nearZeroRadius ≤ 1 / 1600000000 := min_le_right _ _

lemma nearZero_partial_comparison {s : ℂ} (hs : 0 < ‖s‖) (hc : |s.re| ≤ s.im)
    (hη : ‖s‖ ≤ nearZeroRadius) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖positivePartialJ 3 s t - positivePartialJ 3 0 t‖ ≤ 2000 * Real.sqrt ‖s‖ :=
  (Classical.choose_spec exists_nearZero_partial_comparison).2.2 s hs hc
    (hη.trans (min_le_left _ _)) t ht

lemma nearZero_partial_ell_box {s : ℂ} (hs : 0 < ‖s‖) (hc : |s.re| ≤ s.im)
    (hη : ‖s‖ ≤ nearZeroRadius) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    -5 ≤ (positivePartialJ 3 s t).re ∧ (positivePartialJ 3 s t).re ≤ -3 / 2 ∧
      |(positivePartialJ 3 s t).im| ≤ 5 / 2 := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hsmall : Real.sqrt ‖s‖ ≤ 1 / 40000 := (Real.sqrt_le_iff).mpr
    ⟨by norm_num, by nlinarith [hη.trans nearZeroRadius_small]⟩
  have hd : ‖positivePartialJ 3 s t - positivePartialJ 3 0 t‖ ≤ 1 / 20 :=
    (nearZero_partial_comparison hs hc hη ht1).trans (by linarith)
  obtain ⟨h0lo, h0hi, h0im⟩ := critical_zero_partial_ell_box ht
  have hRe := abs_le.mp ((Complex.abs_re_le_norm
    (positivePartialJ 3 s t - positivePartialJ 3 0 t)).trans hd)
  have hIm := abs_le.mp ((Complex.abs_im_le_norm
    (positivePartialJ 3 s t - positivePartialJ 3 0 t)).trans hd)
  rw [Complex.sub_re] at hRe
  rw [Complex.sub_im] at hIm
  refine ⟨by linarith, by linarith, ?_⟩
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp h0im).1], by linarith [(abs_lt.mp h0im).2]⟩

lemma nearZero_predictor_margin {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    nearZeroPredictor 3 s x t ∈ compactReturnDomain ∧
    ‖s‖ / 2 + 1 / ‖x‖ ≤ (nearZeroPredictor 3 s x t).im ∧
    ‖nearZeroPredictor 3 s x t‖ ≤ 2 * (nearZeroPredictor 3 s x t).im ∧
    ‖s‖ / 8 < ‖nearZeroPredictor 3 s x t‖ := by
  obtain ⟨hjlo, hjhi, hjim⟩ := nearZero_partial_ell_box hs.1 hs.2.2.1 hs.2.1 ht
  obtain ⟨he, heR⟩ := hs.inverse_phase
  obtain ⟨hIm, hSector, hNorm⟩ := scalar_predictor_cone hs.2.2.1 he heR hjlo hjhi hjim
  have hp : s - 2 * positivePartialJ 3 s t * x⁻¹ = nearZeroPredictor 3 s x t := by
    unfold nearZeroPredictor
    ring
  rw [hp] at hIm hSector hNorm
  rw [norm_inv, ← one_div] at hIm hNorm
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hρs := hs.2.2.2.2.2.2
  have hinv : 1 / ‖x‖ < ‖s‖ := (div_lt_iff₀ hx).mpr (by nlinarith)
  have hpIm : 0 < (nearZeroPredictor 3 s x t).im := by linarith [hs.1, one_div_pos.mpr hx]
  refine ⟨⟨hpIm, ?_⟩, hIm, hSector, ?_⟩
  · have hh : ‖s‖ < 1 := lt_of_le_of_lt (hs.2.1.trans nearZeroRadius_small) (by norm_num)
    nlinarith [hs.2.1.trans nearZeroRadius_small]
  · have hh := (Complex.im_le_norm (nearZeroPredictor 3 s x t))
    linarith [hs.1]

lemma nearZero_sigma_bounds {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x) :
    0 < ‖criticalSigma x s‖ ∧ ‖criticalSigma x s‖ ≤ 1 / 200 ∧
    ‖s‖ / 2 + 1 / ‖x‖ ≤ (criticalSigma x s).im ∧
    ‖criticalSigma x s‖ ≤ 2 * (criticalSigma x s).im ∧
    ‖criticalSigma x s‖ ≤ 21 * ‖s‖ := by
  have hjlo : -5 ≤ criticalI0.re := by rw [criticalI0_value]; norm_num
  have hjhi : criticalI0.re ≤ -3 / 2 := by rw [criticalI0_value]; norm_num
  have hjim : |criticalI0.im| ≤ 5 / 2 := by
    rw [criticalI0_value]
    norm_num
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hp := Real.sqrt_nonneg 3
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨he, heR⟩ := hs.inverse_phase
  obtain ⟨hIm, hSector, hNorm⟩ := scalar_predictor_cone hs.2.2.1 he heR hjlo hjhi hjim
  have hp : s - 2 * criticalI0 * x⁻¹ = criticalSigma x s := by
    unfold criticalSigma
    ring
  rw [hp] at hIm hSector hNorm
  rw [norm_inv, ← one_div] at hIm hNorm
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hinv : 1 / ‖x‖ < ‖s‖ := (div_lt_iff₀ hx).mpr (by nlinarith [hs.2.2.2.2.2.2])
  have hpIm : 0 < (criticalSigma x s).im := by linarith [hs.1, one_div_pos.mpr hx]
  have hsN : ‖criticalSigma x s‖ ≤ 21 * ‖s‖ := by linarith
  exact ⟨norm_pos_iff.mpr (fun heq => by rw [heq, Complex.zero_im] at hpIm; linarith),
    hsN.trans (by nlinarith [hs.2.1.trans nearZeroRadius_small]), hIm, hSector, hsN⟩

lemma nearZero_critical_predictor_deviation {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖nearZeroPredictor 3 s x t - criticalSigma x s‖ ≤
      (4000 * Real.sqrt ‖s‖ + 6 * ‖criticalCoordinate t‖ ^ 2) / ‖x‖ := by
  have hj := nearZero_partial_comparison hs.1 hs.2.2.1 hs.2.1 ht
  have hz := criticalG_quadratic_bound ht
  have hzero := critical_zero_partial_all ht
  have hbound : ‖positivePartialJ 3 s t - criticalI0‖ ≤
      2000 * Real.sqrt ‖s‖ + 3 * ‖criticalCoordinate t‖ ^ 2 := by
    calc
      _ ≤ ‖positivePartialJ 3 s t - positivePartialJ 3 0 t‖ +
          ‖positivePartialJ 3 0 t - criticalI0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖positivePartialJ 3 s t - positivePartialJ 3 0 t‖ +
          ‖criticalG t - criticalPhi0‖ := by
        congr 2
        rw [hzero]
        ring
      _ ≤ _ := add_le_add hj hz
  have hid : nearZeroPredictor 3 s x t - criticalSigma x s =
      -2 * (positivePartialJ 3 s t - criticalI0) / x := by
    unfold nearZeroPredictor criticalSigma
    ring
  rw [hid, norm_div, norm_mul]
  norm_num only [norm_neg, Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num))
    (norm_nonneg x)).trans_eq (by ring)


def nearZeroWeight (i : Fin 7) (s : ℂ) (t : ℝ) : ℝ :=
  if i = 3 then criticalWeight ‖s‖ t else 1

def nearZeroReferenceParameter (i : Fin 7) (s x : ℂ) : ℂ :=
  if i = 3 then criticalSigma x s else s

def nearZeroReferenceRoot (i : Fin 7) (s x : ℂ) (t : ℝ) : ℂ :=
  positivePieceRoot i (nearZeroReferenceParameter i s x) t

def nearZeroMovingRoot (i : Fin 7) (s x : ℂ) (t : ℝ) (d : ℂ) : ℂ :=
  prefixAnchoredRoot (nearZeroReferenceRoot i s x t) 1
    (nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d)

lemma NearZeroInitial.small {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x) :
    ‖s‖ ≤ 1 / 200 := (hs.2.1.trans nearZeroRadius_small).trans (by norm_num)

lemma NearZeroInitial.fullDomain {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x) :
    s ∈ note9FullDomain := ⟨hs.parameter.1, by linarith [hs.small]⟩

lemma nearZeroWeight_pos {s : ℂ} (hs : 0 < ‖s‖) (i : Fin 7) (t : ℝ) :
    0 < nearZeroWeight i s t := by
  unfold nearZeroWeight
  split_ifs
  · exact criticalWeight_pos hs
  · norm_num

lemma nearZeroWeight_upper {s : ℂ} (hs : ‖s‖ ≤ 1 / 200) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : nearZeroWeight i s t ≤ 3 := by
  unfold nearZeroWeight
  split_ifs
  · unfold criticalWeight
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    nlinarith [criticalCoordinate_norm_le ht, norm_nonneg (criticalCoordinate t)]
  · norm_num

lemma nearZero_noncritical_root_lower {s : ℂ} (hs : ‖s‖ ≤ 1 / 200) (i : Fin 7)
    (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 20 : ℝ) ≤ ‖positivePieceRoot i s t‖ := by
  fin_cases i
  · exact prefix_reference_norm_lower 0 hs ht
  · exact prefix_reference_norm_lower 1 hs ht
  · exact prefix_reference_norm_lower 2 hs ht
  · exact False.elim (hi rfl)
  · exact suffix_reference_norm_lower 0 hs ht
  · exact suffix_reference_norm_lower 1 hs ht
  · exact suffix_reference_norm_lower 2 hs ht

lemma nearZero_static_root_bounds {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nearZeroWeight i s t / 40 ≤ ‖positivePieceRoot i s t‖ ∧
    ‖positivePieceRoot i s t‖ ≤ 20 * nearZeroWeight i s t := by
  by_cases hi : i = 3
  · subst i
    obtain ⟨hl, hu⟩ := criticalReferenceRoot_weight_bounds hs.1 hs.parameter.2 ht
    rw [criticalReferenceRoot_original] at hl hu
    simp only [nearZeroWeight, ite_true]
    have hw := (criticalWeight_pos (t := t) hs.1).le
    exact ⟨by linarith, by linarith⟩
  · rw [nearZeroWeight, ite_eq_right hi]
    exact ⟨by linarith [nearZero_noncritical_root_lower hs.small i hi ht],
      by simpa using positiveRoot_norm (hs.small.trans (by norm_num)) i ht⟩

lemma nearZeroReferenceParameter_mem {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) : nearZeroReferenceParameter i s x ∈ note9FullDomain := by
  unfold nearZeroReferenceParameter
  split_ifs
  · obtain ⟨hσ, hσsmall, _, hσcone, _⟩ := nearZero_sigma_bounds hs
    exact ⟨by linarith, by linarith⟩
  · exact hs.fullDomain

lemma nearZero_reference_root_bounds {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nearZeroWeight i s t / 40 ≤ ‖nearZeroReferenceRoot i s x t‖ ∧
    ‖nearZeroReferenceRoot i s x t‖ ≤ 20 * nearZeroWeight i s t := by
  by_cases hi : i = 3
  · subst i
    obtain ⟨hσ, _, hσIm, hσcone, hσup⟩ := nearZero_sigma_bounds hs
    have hslo : ‖s‖ / 2 ≤ ‖criticalSigma x s‖ := by
      linarith [Complex.im_le_norm (criticalSigma x s), one_div_nonneg.mpr (norm_nonneg x)]
    have hwS := criticalWeight_sq (t := t) hs.1
    have hwσ := criticalWeight_sq (t := t) hσ
    have hpS := criticalWeight_pos (t := t) hs.1
    have hpσ := criticalWeight_pos (t := t) hσ
    have hlow : criticalWeight ‖s‖ t / 2 ≤ criticalWeight ‖criticalSigma x s‖ t := by
      nlinarith [sq_nonneg ‖criticalCoordinate t‖]
    have hupp : criticalWeight ‖criticalSigma x s‖ t ≤ 5 * criticalWeight ‖s‖ t := by
      nlinarith [sq_nonneg ‖criticalCoordinate t‖]
    obtain ⟨hl, hu⟩ := criticalReferenceRoot_weight_bounds hσ hσcone ht
    rw [criticalReferenceRoot_original] at hl hu
    simp only [nearZeroReferenceRoot, nearZeroReferenceParameter, nearZeroWeight, ite_true]
    exact ⟨by linarith, by linarith⟩
  · simpa only [nearZeroReferenceRoot, nearZeroReferenceParameter, nearZeroWeight,
      ite_eq_right hi] using
      nearZero_static_root_bounds hs i ht

lemma nearZero_reference_root_ne_zero {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nearZeroReferenceRoot i s x t ≠ 0 := by
  have hw := nearZeroWeight_pos hs.1 i t
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
    (nearZero_reference_root_bounds hs i ht).1)

lemma nearZeroMovingRoot_square {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (d : ℂ) :
    nearZeroMovingRoot i s x t d ^ 2 =
      nativeCubic (positivePieceCoordinate i t) (nearZeroPredictor i s x t + d) := by
  rw [nearZeroMovingRoot, prefixAnchoredRoot_square (nearZero_reference_root_ne_zero hs i ht)
    (by norm_num), nearZeroReferenceRoot, positivePieceRoot_square]
  norm_num only [div_one]
  unfold nativeCubic
  ring


def nearZeroLog (ρ : ℝ) : ℝ := 1 + Real.log ρ

def nearZeroAnchorRate (E ρ : ℝ) : ℝ :=
  4000000 / Real.sqrt ρ + 400 * (E + 1) * nearZeroLog ρ / ρ

lemma nearZero_partial_bound {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖positivePartialJ i s t‖ ≤ 4800 := by
  apply (compact_partial_norm (by norm_num : (0 : ℝ) ≤ 600) ?_ i ht).trans (by norm_num)
  intro j u hu
  change ‖positivePieceRoot j s u * positivePieceVelocity j u‖ ≤ 600
  rw [norm_mul]
  exact (mul_le_mul (positiveRoot_norm (hs.small.trans (by norm_num)) j hu)
    (seven_velocity_norm j u) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma nearZero_inverse_sqrt_scale {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x) :
    1 / (‖x‖ * Real.sqrt ‖s‖) ≤ 1 / Real.sqrt ‖x‖ := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hrS := Real.sqrt_pos.mpr hs.1
  have hrX := Real.sqrt_pos.mpr hx
  have hs2 := Real.sq_sqrt hs.1.le
  have hx2 := Real.sq_sqrt hx.le
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt hs.2.2.2.2.2.2) hx.le
  have hscale : Real.sqrt ‖x‖ ≤ ‖x‖ * Real.sqrt ‖s‖ := by
    apply (sq_le_sq₀ hrX.le (mul_nonneg hx.le hrS.le)).mp
    rw [mul_pow, hs2, hx2]
    nlinarith
  exact one_div_le_one_div_of_le hrX hscale

set_option maxHeartbeats 1200000 in
-- The rate is uniform for rho*|s|>1, with no upper bound on that product.
lemma nearZero_anchor_ratio_bound {s x d : ℂ} {E : ℝ}
    (hs : NearZeroInitial nearZeroRadius s x) (hE : 0 ≤ E)
    (hsmall : E * nearZeroLog ‖x‖ / ‖x‖ ≤ 1)
    (hd : ‖d‖ ≤ E * nearZeroLog ‖x‖ / ‖x‖ ^ 2)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2‖ ≤ nearZeroAnchorRate E ‖x‖ := by
  have hx1 := hs.2.2.2.1
  have hsp := hs.1
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx1
  have hlog : 0 ≤ nearZeroLog ‖x‖ := by unfold nearZeroLog; linarith [Real.log_nonneg hx1]
  have hsqrt := Real.sqrt_pos.mpr hx
  have hsqrt2 := Real.sq_sqrt hx.le
  have hsqrtrho : Real.sqrt ‖x‖ ≤ ‖x‖ := by nlinarith
  have hd1 : ‖d‖ ≤ 1 / ‖x‖ := hd.trans (by
    have hh := div_le_div_of_nonneg_right hsmall hx.le
    convert hh using 1; ring)
  have hrn := nearZero_reference_root_ne_zero hs i ht
  have hc : 0 < ‖nearZeroReferenceRoot i s x t‖ ^ 2 := pow_pos (norm_pos_iff.mpr hrn) 2
  rw [norm_div, norm_pow]
  by_cases hi : i = 3
  · subst i
    let c := ‖nearZeroReferenceRoot 3 s x t‖ ^ 2
    have hσ := nearZero_sigma_bounds hs
    have hwσ := criticalWeight_sq (t := t) hσ.1
    have hwσp := criticalWeight_pos (t := t) hσ.1
    have hr := (criticalReferenceRoot_weight_bounds hσ.1 hσ.2.2.2.1 ht).1
    have heq : nearZeroReferenceRoot 3 s x t = criticalReferenceRoot (criticalSigma x s) t := by
      simp only [nearZeroReferenceRoot, nearZeroReferenceParameter, ite_true,
        criticalReferenceRoot_original]
    rw [← heq] at hr
    have hσn : ‖s‖ / 2 + 1 / ‖x‖ ≤ ‖criticalSigma x s‖ :=
      hσ.2.2.1.trans (Complex.im_le_norm _)
    have hrSq : criticalWeight ‖criticalSigma x s‖ t ^ 2 / 4 ≤ c := by
      dsimp [c]
      nlinarith [norm_nonneg (nearZeroReferenceRoot 3 s x t)]
    have hcS : ‖s‖ / 8 ≤ c := by
      linarith [sq_nonneg ‖criticalCoordinate t‖, one_div_nonneg.mpr (norm_nonneg x)]
    have hcu : ‖criticalCoordinate t‖ ^ 2 / 4 ≤ c := by
      linarith [norm_nonneg (criticalSigma x s)]
    have hcX : 1 / (4 * ‖x‖) ≤ c := by
      have hh : (1 / ‖x‖) / 4 ≤ c := by linarith [sq_nonneg ‖criticalCoordinate t‖]
      convert hh using 1; ring
    have hnum : ‖nearZeroPredictor 3 s x t - nearZeroReferenceParameter 3 s x + d‖ ≤
        4000 * Real.sqrt ‖s‖ / ‖x‖ + 6 * ‖criticalCoordinate t‖ ^ 2 / ‖x‖ +
          E * nearZeroLog ‖x‖ / ‖x‖ ^ 2 := by
      apply (norm_add_le _ _).trans
      have hh := nearZero_critical_predictor_deviation hs ht
      change ‖nearZeroPredictor 3 s x t - criticalSigma x s‖ + ‖d‖ ≤ _
      exact (add_le_add hh hd).trans_eq (by ring)
    have hA : (4000 * Real.sqrt ‖s‖ / ‖x‖) / c ≤ 32000 / Real.sqrt ‖x‖ := by
      have hsR := Real.sqrt_pos.mpr hs.1
      have hS2 := Real.sq_sqrt hs.1.le
      calc
        _ ≤ (4000 * Real.sqrt ‖s‖ / ‖x‖) / (‖s‖ / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcS
        _ = 32000 * (1 / (‖x‖ * Real.sqrt ‖s‖)) := by
          field_simp
          nlinarith [hS2]
        _ ≤ 32000 * (1 / Real.sqrt ‖x‖) :=
          mul_le_mul_of_nonneg_left (nearZero_inverse_sqrt_scale hs) (by norm_num)
        _ = _ := by ring
    have hU : (6 * ‖criticalCoordinate t‖ ^ 2 / ‖x‖) / c ≤ 24 / ‖x‖ := by
      apply (div_le_iff₀ hc).mpr
      apply (div_le_iff₀ hx).mpr
      calc
        _ ≤ 24 * c := by linarith
        _ = _ := by field_simp; rfl
    have hD : (E * nearZeroLog ‖x‖ / ‖x‖ ^ 2) / c ≤
        4 * E * nearZeroLog ‖x‖ / ‖x‖ := by
      calc
        _ ≤ (E * nearZeroLog ‖x‖ / ‖x‖ ^ 2) / (1 / (4 * ‖x‖)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcX
        _ = _ := by field_simp
    calc
      _ ≤ (4000 * Real.sqrt ‖s‖ / ‖x‖ + 6 * ‖criticalCoordinate t‖ ^ 2 / ‖x‖ +
          E * nearZeroLog ‖x‖ / ‖x‖ ^ 2) / c :=
        div_le_div_of_nonneg_right hnum hc.le
      _ ≤ 32000 / Real.sqrt ‖x‖ + 24 / ‖x‖ +
          4 * E * nearZeroLog ‖x‖ / ‖x‖ := by
        rw [add_div, add_div]
        exact add_le_add (add_le_add hA hU) hD
      _ ≤ nearZeroAnchorRate E ‖x‖ := by
        have hh : 24 / ‖x‖ ≤ 24 / Real.sqrt ‖x‖ :=
          div_le_div_of_nonneg_left (by norm_num) hsqrt hsqrtrho
        have htE : 4 * E * nearZeroLog ‖x‖ / ‖x‖ ≤
            400 * (E + 1) * nearZeroLog ‖x‖ / ‖x‖ := by
          have hh := mul_le_mul_of_nonneg_right (show 4 * E ≤ 400 * (E + 1) by linarith)
            (div_nonneg hlog hx.le)
          convert hh using 1 <;> ring
        calc
          _ ≤ 32000 / Real.sqrt ‖x‖ + 24 / Real.sqrt ‖x‖ +
              400 * (E + 1) * nearZeroLog ‖x‖ / ‖x‖ := by
            have hadd : 32000 / Real.sqrt ‖x‖ + 24 / ‖x‖ ≤
                32000 / Real.sqrt ‖x‖ + 24 / Real.sqrt ‖x‖ := by linarith
            exact add_le_add hadd htE
          _ = 32024 / Real.sqrt ‖x‖ + 400 * (E + 1) * nearZeroLog ‖x‖ / ‖x‖ := by ring
          _ ≤ _ := by unfold nearZeroAnchorRate; gcongr; norm_num
  · have href : nearZeroReferenceRoot i s x t = positivePieceRoot i s t := by
      simp only [nearZeroReferenceRoot, nearZeroReferenceParameter, ite_eq_right hi]
    have hr := nearZero_noncritical_root_lower hs.small i hi ht
    have hc1 : (1 / 400 : ℝ) ≤ ‖nearZeroReferenceRoot i s x t‖ ^ 2 := by
      rw [href]
      nlinarith [norm_nonneg (positivePieceRoot i s t)]
    have hnum : ‖nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d‖ ≤
        9601 / ‖x‖ := by
      have hj := nearZero_partial_bound hs i ht
      have hid : nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d =
          -2 * positivePartialJ i s t / x + d := by
        rw [nearZeroReferenceParameter, ite_eq_right hi]
        unfold nearZeroPredictor
        ring
      rw [hid]
      apply (norm_add_le _ _).trans
      rw [norm_div, norm_mul]
      norm_num only [norm_neg, Complex.norm_ofNat]
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj
        (by norm_num : (0 : ℝ) ≤ 2)) hx.le
      calc
        _ ≤ 2 * 4800 / ‖x‖ + 1 / ‖x‖ := add_le_add hh hd1
        _ = _ := by ring
    calc
      _ ≤ (9601 / ‖x‖) / (1 / 400 : ℝ) :=
        (div_le_div_of_nonneg_right hnum hc.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hc1)
      _ = 3840400 / ‖x‖ := by ring
      _ ≤ 3840400 / Real.sqrt ‖x‖ :=
        div_le_div_of_nonneg_left (by norm_num) hsqrt hsqrtrho
      _ ≤ nearZeroAnchorRate E ‖x‖ := by
        unfold nearZeroAnchorRate
        have hterm : 0 ≤ 400 * (E + 1) * nearZeroLog ‖x‖ / ‖x‖ := by positivity
        have hh : 3840400 / Real.sqrt ‖x‖ ≤ 4000000 / Real.sqrt ‖x‖ := by gcongr; norm_num
        linarith


lemma nearZeroLog_div_tendsto : Tendsto (fun ρ : ℝ => nearZeroLog ρ / ρ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun ρ : ℝ => Real.log ρ / ρ) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add hlog
  convert hh using 1
  · funext ρ
    unfold nearZeroLog
    ring
  · norm_num

lemma nearZeroAnchorRate_tendsto (E : ℝ) :
    Tendsto (nearZeroAnchorRate E) atTop (𝓝 0) := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop
  have hh := (hi.const_mul 4000000).add
    (nearZeroLog_div_tendsto.const_mul (400 * (E + 1)))
  convert hh using 1
  · funext ρ
    unfold nearZeroAnchorRate
    dsimp only [Function.comp_apply]
    ring
  · norm_num

def nearZeroFactorRadius : ℝ := Classical.choose exists_critical_factor_disk

lemma nearZeroFactorRadius_pos : 0 < nearZeroFactorRadius :=
  (Classical.choose_spec exists_critical_factor_disk).1

lemma nearZeroFactorRadius_small : nearZeroFactorRadius ≤ 1 / 4 :=
  (Classical.choose_spec exists_critical_factor_disk).2.1

lemma nearZeroFactorRadius_spec {q : ℂ} (hq : ‖q‖ ≤ nearZeroFactorRadius) :
    ‖prefixRootFactor q - 1‖ ≤ 1 / 4 :=
  (Classical.choose_spec exists_critical_factor_disk).2.2 q hq

lemma exists_nearZero_anchor_threshold (E : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ ρ : ℝ, T ≤ ρ →
    1 ≤ ρ ∧ E * nearZeroLog ρ / ρ ≤ 1 ∧ nearZeroAnchorRate E ρ ≤ nearZeroFactorRadius := by
  have hE := nearZeroLog_div_tendsto.const_mul E
  have hE' : Tendsto (fun ρ : ℝ => E * nearZeroLog ρ / ρ) atTop (𝓝 0) := by
    convert hE using 1 <;> first | funext ρ; ring | simp
  have hlarge := (hE'.eventually_le_const (by norm_num : (0 : ℝ) < 1)).and
    ((nearZeroAnchorRate_tendsto E).eventually_le_const nearZeroFactorRadius_pos)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hlarge
  refine ⟨max T₀ 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro ρ hρ
  exact ⟨(le_max_right _ _).trans hρ, hT₀ ρ ((le_max_left _ _).trans hρ)⟩

lemma nearZero_moving_root_bounds {s x d : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4) :
    nearZeroWeight i s t / 100 ≤ ‖nearZeroMovingRoot i s x t d‖ ∧
    ‖nearZeroMovingRoot i s x t d‖ ≤ 40 * nearZeroWeight i s t := by
  have hf := critical_factor_bounds hq
  have hwp := nearZeroWeight_pos hs.1 i t
  obtain ⟨hrl, hru⟩ := nearZero_reference_root_bounds hs i ht
  have hh := prefixAnchoredRoot_norm_lower (r := nearZeroReferenceRoot i s x t)
    (x := (1 : ℂ)) (B := nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d)
    (by simpa only [one_mul] using hf.1)
  constructor
  · change _ ≤ ‖prefixAnchoredRoot _ _ _‖
    linarith
  · rw [nearZeroMovingRoot, prefixAnchoredRoot, norm_mul]
    simp only [one_mul]
    calc
      _ ≤ (20 * nearZeroWeight i s t) * 2 :=
        mul_le_mul hru hf.2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

lemma nearZero_reference_static_sum_lower {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖nearZeroReferenceRoot i s x t‖ ≤
      ‖nearZeroReferenceRoot i s x t + positivePieceRoot i s t‖ := by
  by_cases hi : i = 3
  · subst i
    have hσ := nearZero_sigma_bounds hs
    have hσI : 0 ≤ (criticalSigma x s).im := by linarith
    have hc0 : 0 ≤ (nativeCubic (criticalCoordinate t) 0).im :=
      (by positivity : 0 ≤ (2 / 3 : ℝ) * ‖criticalCoordinate t‖ ^ 2).trans
        (criticalRadicand_im_lower ht)
    have him (p : ℂ) (hp : 0 ≤ p.im) : 0 ≤ (nativeCubic (criticalCoordinate t) p).im := by
      have he : nativeCubic (criticalCoordinate t) p =
          nativeCubic (criticalCoordinate t) 0 + p := by
        unfold nativeCubic
        ring
      rw [he, Complex.add_im]
      linarith
    have hqσ := complex_sqrt_first_quadrant (him _ hσI)
    have hqs := complex_sqrt_first_quadrant (him _ hs.parameter.1.le)
    have hh := first_quadrant_sum_norm_lower hqσ.1 hqσ.2 hqs.1 hqs.2
    change ‖criticalReferenceRoot (criticalSigma x s) t‖ ≤
      ‖criticalReferenceRoot (criticalSigma x s) t + criticalReferenceRoot s t‖ at hh
    simpa only [nearZeroReferenceRoot, nearZeroReferenceParameter, ite_true,
      criticalReferenceRoot_original] using hh
  · have he : nearZeroReferenceRoot i s x t = positivePieceRoot i s t := by
      simp only [nearZeroReferenceRoot, nearZeroReferenceParameter, ite_eq_right hi]
    rw [he, ← two_mul, norm_mul]
    norm_num only [Complex.norm_ofNat]
    linarith [norm_nonneg (positivePieceRoot i s t)]

lemma nearZero_moving_static_sum_lower {s x d : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4) :
    nearZeroWeight i s t / 100 ≤
      ‖nearZeroMovingRoot i s x t d + positivePieceRoot i s t‖ := by
  have hclose : ‖nearZeroMovingRoot i s x t d - nearZeroReferenceRoot i s x t‖ ≤
      ‖nearZeroReferenceRoot i s x t‖ / 4 := by
    have he : nearZeroMovingRoot i s x t d - nearZeroReferenceRoot i s x t =
        nearZeroReferenceRoot i s x t *
          (prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
            nearZeroReferenceRoot i s x t ^ 2) - 1) := by
      unfold nearZeroMovingRoot prefixAnchoredRoot
      norm_num only [one_mul]
      ring
    rw [he, norm_mul]
    exact (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans_eq (by ring)
  have hsum := nearZero_reference_static_sum_lower hs i ht
  have htau := norm_sub_norm_le
    (nearZeroReferenceRoot i s x t + positivePieceRoot i s t)
    (nearZeroReferenceRoot i s x t - nearZeroMovingRoot i s x t d)
  rw [show nearZeroReferenceRoot i s x t + positivePieceRoot i s t -
      (nearZeroReferenceRoot i s x t - nearZeroMovingRoot i s x t d) =
      nearZeroMovingRoot i s x t d + positivePieceRoot i s t by ring,
    norm_sub_rev (nearZeroReferenceRoot i s x t)] at htau
  have hgap := (nearZero_reference_root_bounds hs i ht).1
  have hw := nearZeroWeight_pos hs.1 i t
  linarith


lemma nearZeroWeight_continuous (i : Fin 7) (s : ℂ) : Continuous (nearZeroWeight i s) := by
  unfold nearZeroWeight
  split_ifs
  · exact criticalWeight_continuous ‖s‖
  · exact continuous_const

def nearZeroDensity (k : ℕ) (i : Fin 7) (s : ℂ) (t : ℝ) : ℝ :=
  ‖positivePieceVelocity i t‖ / nearZeroWeight i s t ^ k

def nearZeroMass (k : ℕ) (s : ℂ) : ℝ :=
  ∑ i : Fin 7, ∫ t : ℝ in (0 : ℝ)..1, nearZeroDensity k i s t

lemma nearZeroDensity_nonneg (k : ℕ) (i : Fin 7) {s : ℂ} (hs : 0 < ‖s‖) (t : ℝ) :
    0 ≤ nearZeroDensity k i s t := div_nonneg (norm_nonneg _)
      (pow_nonneg (nearZeroWeight_pos hs i t).le k)

lemma nearZeroDensity_continuous (k : ℕ) (i : Fin 7) {s : ℂ} (hs : 0 < ‖s‖) :
    Continuous (nearZeroDensity k i s) :=
  (seven_velocity_continuous i).norm.div ((nearZeroWeight_continuous i s).pow k)
    (fun t => pow_ne_zero k (nearZeroWeight_pos hs i t).ne')

lemma nearZeroDensity_integral_nonneg (k : ℕ) (i : Fin 7) {s : ℂ} (hs : 0 < ‖s‖) :
    0 ≤ ∫ t : ℝ in (0 : ℝ)..1, nearZeroDensity k i s t :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (nearZeroDensity_nonneg k i hs)

lemma nearZero_noncritical_mass {s : ℂ} (_hs : 0 < ‖s‖) (k : ℕ) (i : Fin 7) (hi : i ≠ 3) :
    (∫ t : ℝ in (0 : ℝ)..1, nearZeroDensity k i s t) ≤ 30 := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := nearZeroDensity k i s) (C := (30 : ℝ)) (a := (0 : ℝ)) (b := 1) (fun t _ => by
      simp only [nearZeroDensity, nearZeroWeight, ite_eq_right hi, one_pow, div_one,
        Real.norm_eq_abs, abs_norm]
      exact seven_velocity_norm i t)
  exact (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh)

lemma nearZero_critical_density (k : ℕ) (s : ℂ) (t : ℝ) :
    nearZeroDensity k 3 s t = criticalSpeed / criticalWeight ‖s‖ t ^ k := by
  unfold nearZeroDensity nearZeroWeight
  rw [ite_eq_left (rfl : (3 : Fin 7) = 3), ← criticalVelocity_original, criticalVelocity_norm]

set_option maxHeartbeats 800000 in
-- Both singular kernels are integrated before taking a uniform bound.
lemma nearZero_weighted_masses {s : ℂ} (hs : 0 < ‖s‖) (hsmall : ‖s‖ ≤ 1) :
    nearZeroMass 1 s ≤ 256 * (1 + Real.log (1 / ‖s‖)) ∧ nearZeroMass 3 s ≤ 256 / ‖s‖ := by
  let I (k : ℕ) (i : Fin 7) := ∫ t : ℝ in (0 : ℝ)..1, nearZeroDensity k i s t
  have h1 : I 1 3 ≤ 12 * (1 + Real.log (1 / ‖s‖)) := by
    simpa only [I, nearZero_critical_density, pow_one] using
      critical_inverse_weight_integral hs hsmall (t := 1) (by norm_num)
  have h3 : I 3 3 ≤ 2 / ‖s‖ := by
    have hh := critical_inverse_cube_integral hs 1
    exact (le_abs_self _).trans (by simpa only [I, nearZero_critical_density] using hh)
  have hn1 (i : Fin 7) (hi : i ≠ 3) : I 1 i ≤ 30 := nearZero_noncritical_mass hs 1 i hi
  have hn3 (i : Fin 7) (hi : i ≠ 3) : I 3 i ≤ 30 := nearZero_noncritical_mass hs 3 i hi
  have hsum (k : ℕ) : nearZeroMass k s ≤ 180 + I k 3 := by
    unfold nearZeroMass
    change (∑ i : Fin 7, I k i) ≤ _
    norm_num only [Fin.sum_univ_succ]
    have h0 := nearZero_noncritical_mass hs k (0 : Fin 7) (by decide)
    have h1' := nearZero_noncritical_mass hs k (1 : Fin 7) (by decide)
    have h2 := nearZero_noncritical_mass hs k (2 : Fin 7) (by decide)
    have h4 := nearZero_noncritical_mass hs k (4 : Fin 7) (by decide)
    have h5 := nearZero_noncritical_mass hs k (5 : Fin 7) (by decide)
    have h6 := nearZero_noncritical_mass hs k (6 : Fin 7) (by decide)
    change _ ≤ 180 + I k 3
    change I k 0 ≤ 30 at h0
    change I k 1 ≤ 30 at h1'
    change I k 2 ≤ 30 at h2
    change I k 4 ≤ 30 at h4
    change I k 5 ≤ 30 at h5
    change I k 6 ≤ 30 at h6
    change I k 0 + (I k 1 + (I k 2 + (I k 3 + (I k 4 + (I k 5 + (I k 6 + 0)))))) ≤ _
    linarith
  have hlog : 0 ≤ Real.log (1 / ‖s‖) := Real.log_nonneg ((one_le_div hs).mpr hsmall)
  constructor
  · linarith [hsum 1]
  · have hinv : 1 ≤ 1 / ‖s‖ := (one_le_div hs).mpr hsmall
    apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_right (hsum 3) hs.le
    have hi := (le_div_iff₀ hs).mp h3
    nlinarith


lemma nearZeroMovingRoot_static_difference {s x d : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖nearZeroMovingRoot i s x t d - positivePieceRoot i s t‖ ≤
      100 * ‖nearZeroPredictor i s x t + d - s‖ / nearZeroWeight i s t := by
  have he : (nearZeroMovingRoot i s x t d - positivePieceRoot i s t) *
      (nearZeroMovingRoot i s x t d + positivePieceRoot i s t) =
      nearZeroPredictor i s x t + d - s := by
    have hR := nearZeroMovingRoot_square hs i ht d
    have hr := positivePieceRoot_square i s t
    unfold nativeCubic at hR hr
    linear_combination hR - hr
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have hw := nearZeroWeight_pos hs.1 i t
  have hgap := nearZero_moving_static_sum_lower hs i ht hq
  apply (le_div_iff₀ hw).mpr
  nlinarith [mul_le_mul_of_nonneg_left hgap
    (norm_nonneg (nearZeroMovingRoot i s x t d - positivePieceRoot i s t))]

lemma nearZeroMovingRoot_difference {s x d e : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4)
    (he : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + e) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖nearZeroMovingRoot i s x t d - nearZeroMovingRoot i s x t e‖ ≤
      100 * ‖d - e‖ / nearZeroWeight i s t := by
  have hwp := nearZeroWeight_pos hs.1 i t
  have hrn := nearZero_reference_root_ne_zero hs i ht
  have hdf := (critical_factor_bounds hd).1
  have hef := (critical_factor_bounds he).1
  have hh := prefixAnchoredRoot_lipschitz hrn (x := (1 : ℂ)) (by norm_num)
    (B := nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d)
    (C := nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + e)
    (by simpa only [one_mul] using hdf) (by simpa only [one_mul] using hef)
  simp only [norm_one, one_mul] at hh
  have hid : (nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) -
      (nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + e) = d - e := by ring
  rw [hid] at hh
  change ‖nearZeroMovingRoot i s x t d - nearZeroMovingRoot i s x t e‖ ≤ _ at hh
  calc
    _ ≤ ‖d - e‖ / ‖nearZeroReferenceRoot i s x t‖ := hh
    _ ≤ ‖d - e‖ / (nearZeroWeight i s t / 40) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (nearZero_reference_root_bounds hs i ht).1
    _ ≤ _ := by field_simp; nlinarith [norm_nonneg (d - e)]

lemma nearZeroMovingRoot_inverse_difference {s x d e : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4)
    (he : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + e) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖(nearZeroMovingRoot i s x t d)⁻¹ - (nearZeroMovingRoot i s x t e)⁻¹‖ ≤
      1000000 * ‖d - e‖ / nearZeroWeight i s t ^ 3 := by
  let U := nearZeroMovingRoot i s x t d
  let V := nearZeroMovingRoot i s x t e
  have hw := nearZeroWeight_pos hs.1 i t
  have hU := (nearZero_moving_root_bounds hs i ht hd).1
  have hV := (nearZero_moving_root_bounds hs i ht he).1
  have hUn : U ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hU)
  have hVn : V ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hV)
  have hid : U⁻¹ - V⁻¹ = (V - U) / (U * V) := by field_simp
  change ‖U⁻¹ - V⁻¹‖ ≤ _
  rw [hid, norm_div, norm_mul, norm_sub_rev]
  have hp : nearZeroWeight i s t ^ 2 / 10000 ≤ ‖U‖ * ‖V‖ := by
    convert (mul_le_mul hU hV (by positivity) (norm_nonneg U)) using 1
    ring
  calc
    _ ≤ (100 * ‖d - e‖ / nearZeroWeight i s t) / (nearZeroWeight i s t ^ 2 / 10000) :=
      (div_le_div_of_nonneg_right (nearZeroMovingRoot_difference hs i ht hd he)
        (mul_nonneg (norm_nonneg U) (norm_nonneg V))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)
    _ = _ := by field_simp; ring

theorem exists_nearZero_root_kernel (E : ℝ) (hE : 0 ≤ E) :
    ∃ T : ℝ, 0 < T ∧ ∀ s x : ℂ, NearZeroInitial nearZeroRadius s x → T ≤ ‖x‖ →
      ∀ (i : Fin 7) t, t ∈ Icc (0 : ℝ) 1 → ∀ d : ℂ,
        ‖d‖ ≤ E * nearZeroLog ‖x‖ / ‖x‖ ^ 2 →
        ‖(nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
          nearZeroReferenceRoot i s x t ^ 2‖ ≤ nearZeroFactorRadius ∧
        ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
          nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4 ∧
        nearZeroWeight i s t / 100 ≤ ‖nearZeroMovingRoot i s x t d‖ ∧
        ‖nearZeroMovingRoot i s x t d‖ ≤ 40 * nearZeroWeight i s t ∧
        nearZeroWeight i s t / 100 ≤
          ‖nearZeroMovingRoot i s x t d + positivePieceRoot i s t‖ := by
  obtain ⟨T, hT, hth⟩ := exists_nearZero_anchor_threshold E
  refine ⟨T, hT, ?_⟩
  intro s x hs hx i t ht d hd
  have hbudget := hth ‖x‖ hx
  have hq := (nearZero_anchor_ratio_bound hs hE hbudget.2.1 hd i ht).trans hbudget.2.2
  have hf := nearZeroFactorRadius_spec hq
  obtain ⟨hlo, hup⟩ := nearZero_moving_root_bounds hs i ht hf
  exact ⟨hq, hf, hlo, hup, nearZero_moving_static_sum_lower hs i ht hf⟩


lemma nearZeroReferenceParameter_small {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) : ‖nearZeroReferenceParameter i s x‖ ≤ 1 / 200 := by
  unfold nearZeroReferenceParameter
  split_ifs
  · exact (nearZero_sigma_bounds hs).2.1
  · exact hs.small

lemma nearZero_reference_norm_upper {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖nearZeroReferenceRoot i s x t‖ ≤ 20 :=
  positiveRoot_norm ((nearZeroReferenceParameter_small hs i).trans (by norm_num)) i ht

lemma nearZeroMovingRoot_norm_upper {s x d : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖nearZeroMovingRoot i s x t d‖ ≤ 40 := by
  have hf := (critical_factor_bounds hq).2
  rw [nearZeroMovingRoot, prefixAnchoredRoot, norm_mul]
  simp only [one_mul]
  exact (mul_le_mul (nearZero_reference_norm_upper hs i ht) hf
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 800000 in
-- The root is continuous on the whole closed piece because its actual factor stays off the cut.
lemma nearZeroMovingRoot_continuous {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) (d : ℝ → ℂ)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1))
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d t) /
        nearZeroReferenceRoot i s x t ^ 2‖ ≤ 1 / 4) :
    ContinuousOn (fun t => nearZeroMovingRoot i s x t (d t)) (Icc (0 : ℝ) 1) := by
  have hr : ContinuousOn (nearZeroReferenceRoot i s x) (Icc (0 : ℝ) 1) :=
    seven_reference_continuousOn i (nearZeroReferenceParameter_mem hs i)
  have hp : ContinuousOn (nearZeroPredictor i s x) (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub ((continuousOn_const.mul
      (positivePartialJ_continuousOn i hs.fullDomain)).div_const x)
  let Q := fun t => (nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d t) /
    nearZeroReferenceRoot i s x t ^ 2
  have hQ : ContinuousOn Q (Icc (0 : ℝ) 1) :=
    ((hp.sub continuousOn_const).add hd).div (hr.pow 2)
      (fun t ht => pow_ne_zero 2 (nearZero_reference_root_ne_zero hs i ht))
  have hFactor : ContinuousOn (fun t => prefixRootFactor (Q t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hRe := (abs_le.mp (Complex.abs_re_le_norm (Q t))).1
    have hQn : ‖Q t‖ ≤ 1 / 4 := hq t ht
    have hCut : 0 ≤ (1 + Q t).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hh : ContinuousWithinAt (fun u : ℝ => Complex.sqrt (1 + Q u)) (Icc (0 : ℝ) 1) t :=
      ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => 1 + Q u) (g := Complex.sqrt)
        (Complex.continuousAt_sqrt (Or.inl hCut)) ((continuousOn_const.add hQ) t ht)
    exact hh
  have hh := hr.mul hFactor
  apply hh.congr
  intro t _ht
  simp only [nearZeroMovingRoot, prefixAnchoredRoot, one_mul, Q, Pi.mul_apply]

end WP.Analysis.PainleveNearZeroReturn
