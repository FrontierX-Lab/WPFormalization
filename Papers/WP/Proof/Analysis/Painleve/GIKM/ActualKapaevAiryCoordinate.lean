import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleLaxGauge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryFrameSectorMatching
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The actual Airy coordinate at the simple turning point of the original
shifted Kapaev phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveKapaevActual
open scoped Topology

/-- The original constant in the simple turning-point scaling. -/
def airyScale (a : ℝ) : ℂ := ((6 * a) ^ (1 / 3 : ℝ) : ℝ)

private def airyCorrection (a : ℝ) (u : ℂ) : ℂ :=
  (1 - u / (5 * (a : ℂ))) ^ (1 / 3 : ℂ)

/-- The Airy coordinate in the local variable (u = λ + 2a), before
the sector-dependent rotation of the Airy frame. -/
def kapaevAiryCoordinate (a : ℝ) (u : ℂ) : ℂ :=
  airyScale a ^ 2 * u * airyCorrection a u ^ 2

/-- The original Airy coordinate is measurable in the physical displacement. -/
theorem measurable_kapaevAiryCoordinate (a : ℝ) : Measurable (kapaevAiryCoordinate a) := by
  unfold kapaevAiryCoordinate airyCorrection
  fun_prop

private lemma airyScale_cubed {a : ℝ} (ha : 0 < a) : airyScale a ^ 3 = 6 * (a : ℂ) := by
  unfold airyScale
  rw [← ofReal_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 6 * a)]
  norm_num

private lemma airyScale_re_pos {a : ℝ} (ha : 0 < a) : 0 < (airyScale a).re := by
  rw [airyScale, ofReal_re]
  positivity

private lemma airyCorrection_cubed (a : ℝ) (u : ℂ) :
    airyCorrection a u ^ 3 = 1 - u / (5 * (a : ℂ)) := by
  unfold airyCorrection
  rw [← Complex.cpow_nat_mul]
  norm_num

private lemma airyCorrection_at_zero (a : ℝ) : airyCorrection a 0 = 1 := by
  simp [airyCorrection]

private lemma analyticAt_airyCorrection_zero (a : ℝ) : AnalyticAt ℂ (airyCorrection a) 0 := by
  have h : AnalyticAt ℂ (fun u : ℂ => 1 - u / (5 * (a : ℂ))) 0 :=
    analyticAt_const.sub analyticAt_id.div_const
  have hOne : (1 - (0 : ℂ) / (5 * (a : ℂ))) ∈ slitPlane := by
    simp only [zero_div, sub_zero]
    exact Or.inl (by norm_num)
  exact h.cpow analyticAt_const hOne

/-- The Airy coordinate is holomorphic at the original turning point. -/
theorem analyticAt_kapaevAiryCoordinate_zero (a : ℝ) :
    AnalyticAt ℂ (kapaevAiryCoordinate a) 0 :=
  (analyticAt_const.mul analyticAt_id).mul ((analyticAt_airyCorrection_zero a).pow 2)

theorem kapaevAiryCoordinate_zero (a : ℝ) : kapaevAiryCoordinate a 0 = 0 := by
  simp [kapaevAiryCoordinate]

/-- The exact derivative needed for the original local Airy chart. -/
theorem hasDerivAt_kapaevAiryCoordinate_zero (a : ℝ) :
    HasDerivAt (kapaevAiryCoordinate a) (airyScale a ^ 2) 0 := by
  have hQ := (analyticAt_airyCorrection_zero a).differentiableAt.hasDerivAt
  have h := (((hasDerivAt_id (0 : ℂ)).const_mul (airyScale a ^ 2)).mul (hQ.pow 2))
  have he : (fun y : ℂ => airyScale a ^ 2 * y) * airyCorrection a ^ 2 =
      kapaevAiryCoordinate a := rfl
  simp only [id_eq] at h
  rw [he] at h
  simpa only [Pi.pow_apply, airyCorrection_at_zero, one_pow, mul_one,
    mul_zero, zero_mul, add_zero] using h

/-- The same Airy coordinate has a genuine two-sided holomorphic local
inverse on the original neighborhood. -/
theorem exists_kapaevAiryCoordinate_localInverse {a : ℝ} (ha : 0 < a) :
    ∃ inv : ℂ → ℂ, AnalyticAt ℂ inv 0 ∧
      (∀ᶠ u in 𝓝 0, inv (kapaevAiryCoordinate a u) = u) ∧
      (∀ᶠ z in 𝓝 0, kapaevAiryCoordinate a (inv z) = z) := by
  have hA := analyticAt_kapaevAiryCoordinate_zero a
  have hn : deriv (kapaevAiryCoordinate a) 0 ≠ 0 := by
    rw [(hasDerivAt_kapaevAiryCoordinate_zero a).deriv]
    apply pow_ne_zero
    intro h
    have hp := airyScale_re_pos ha
    rw [h, zero_re] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  let inv := hA.hasStrictDerivAt.localInverse _ _ _ hn
  refine ⟨inv, ?_, ?_, ?_⟩
  · simpa only [kapaevAiryCoordinate_zero] using hA.analyticAt_localInverse hn
  · exact hA.hasStrictDerivAt.eventually_left_inverse hn
  · simpa only [kapaevAiryCoordinate_zero] using hA.hasStrictDerivAt.eventually_right_inverse hn

/-- On its indicated original branch, the Airy phase is exactly the
negative of the original Kapaev shifted phase. -/
theorem kapaevG_eq_airy_phase {a : ℝ} (ha : 0 < a) (u : ℂ)
    (h : 0 < (branchRoot u * airyCorrection a u).re) :
    kapaevG a (u - 2 * (a : ℂ)) =
      -(2 / 3 : ℂ) * branchRoot (kapaevAiryCoordinate a u) ^ 3 := by
  let r := branchRoot u
  let q := airyCorrection a u
  let m := airyScale a
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hr₂ : r ^ 2 = u := branchRoot_sq _
  have hq₃ : q ^ 3 = 1 - u / (5 * (a : ℂ)) := airyCorrection_cubed _ _
  have hm₃ : m ^ 3 = 6 * (a : ℂ) := airyScale_cubed ha
  have hpositive : 0 < (m * (r * q)).re := by
    change 0 < ((((6 * a) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (r * q)).re
    rw [re_ofReal_mul]
    exact mul_pos (airyScale_re_pos ha) h
  have ht : (m * (r * q)) ^ 2 = kapaevAiryCoordinate a u := by
    change (m * (r * q)) ^ 2 = m ^ 2 * u * q ^ 2
    rw [mul_pow, mul_pow, hr₂]
    ring
  rw [kapaevG_root_form, sub_add_cancel, ← ht, branchRoot_square_of_re_pos hpositive]
  change (4 / 5 : ℂ) * r ^ 5 - 4 * (a : ℂ) * r ^ 3 =
    -(2 / 3 : ℂ) * (m * (r * q)) ^ 3
  rw [mul_pow, mul_pow, hm₃, hq₃, ← hr₂]
  field_simp [ha₀]
  ring

/-- The scalar root in the analytic factor of the original Airy gauge. -/
def kapaevAiryPrefactorRoot (a : ℝ) (u : ℂ) : ℂ :=
  branchRoot (airyScale a * airyCorrection a u)

theorem measurable_kapaevAiryPrefactorRoot (a : ℝ) : Measurable (kapaevAiryPrefactorRoot a) := by
  unfold kapaevAiryPrefactorRoot branchRoot airyCorrection
  fun_prop

/-- The correction factor has no singularity at the actual turning point. -/
theorem analyticAt_kapaevAiryPrefactorRoot_zero {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℂ (kapaevAiryPrefactorRoot a) 0 := by
  unfold kapaevAiryPrefactorRoot branchRoot
  have h : AnalyticAt ℂ (fun u : ℂ => airyScale a * airyCorrection a u) 0 :=
    analyticAt_const.mul (analyticAt_airyCorrection_zero a)
  exact h.cpow analyticAt_const
    (Or.inl (by simpa only [airyCorrection_at_zero, mul_one] using airyScale_re_pos ha))

/-- On the designated quarter-power branch the Airy gauge and the analytic
factor recover the exact original shifted branch gauge. -/
theorem kapaevAiryPrefactor_matches_branchGauge {a : ℝ} (ha : 0 < a) (u : ℂ)
    (hu : u ≠ 0) (hQ : airyCorrection a u ≠ 0)
    (harg : |arg (kapaevAiryPrefactorRoot a u * branchQuarter u)| < Real.pi / 4) :
    let b := kapaevAiryPrefactorRoot a u
    (!![b⁻¹, 0; 0, b] : Mat2) * branchGauge (kapaevAiryCoordinate a u) = branchGauge u := by
  let b := kapaevAiryPrefactorRoot a u
  have hm : airyScale a ≠ 0 := by
    intro h
    have hp := airyScale_re_pos ha
    rw [h, zero_re] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  have hb : b ≠ 0 := branchRoot_ne_zero (mul_ne_zero hm hQ)
  have hq : branchQuarter u ≠ 0 := branchQuarter_ne_zero hu
  have hFourth : (b * branchQuarter u) ^ 4 = kapaevAiryCoordinate a u := by
    have hb2 : b ^ 2 = airyScale a * airyCorrection a u := branchRoot_sq _
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, mul_pow, hb2, branchQuarter_sq,
      mul_pow, mul_pow, branchRoot_sq]
    unfold kapaevAiryCoordinate
    ring
  have hQuarter : branchQuarter (kapaevAiryCoordinate a u) = b * branchQuarter u := by
    rw [← hFourth, branchQuarter, one_div]
    exact Complex.pow_cpow_ofNat_inv (n := 4) (abs_lt.mp harg).1 (abs_lt.mp harg).2.le
  change (!![b⁻¹, 0; 0, b] : Mat2) * branchGauge (kapaevAiryCoordinate a u) = branchGauge u
  unfold branchGauge
  rw [hQuarter, ← mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hb, hq]

open Matrix
open scoped Matrix.Norms.Elementwise

lemma branchGaugeInv_eq_airy_leading_inverse (z : ℂ) :
    branchGaugeInv z = (1 / (Real.sqrt 2 : ℂ)) • ActualAiry.airyQ *
      Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] := by
  simp only [branchGaugeInv, infinityUnit, ActualAiry.airyQ, branchQuarter, one_div,
    show (-1 / 4 : ℂ) = -(1 / 4 : ℂ) by norm_num, Complex.cpow_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The literal Airy model transplanted to the original spectral variable
and multiplied by the analytic turning-point prefactor. -/
def kapaevAiryLocalFrame (a : ℝ) (u : ℂ) : Mat2 :=
  let b := kapaevAiryPrefactorRoot a u
  (!![b⁻¹, 0; 0, b] : Mat2) * ActualAiry.actualAiryModel (kapaevAiryCoordinate a u)

/-- The literal transplanted frame, normalized by the original shifted
branch gauge and the exact original phase with the Airy ordering. -/
def kapaevAiryNormalizedLocalFrame (a : ℝ) (u : ℂ) : Mat2 :=
  branchGaugeInv u * kapaevAiryLocalFrame a u *
    Matrix.diagonal ![exp (kapaevG a (u - 2 * (a : ℂ))),
      exp (-kapaevG a (u - 2 * (a : ℂ)))]

/-- The transplanted frame has exactly the original Airy-sector
normalization, with its branch rotation and prefactor included. -/
theorem kapaevAiryNormalizedLocalFrame_eq {a : ℝ} (ha : 0 < a) (u : ℂ)
    (hu : u ≠ 0) (hQ : airyCorrection a u ≠ 0)
    (hPhase : 0 < (branchRoot u * airyCorrection a u).re)
    (hQuarter : |arg (kapaevAiryPrefactorRoot a u * branchQuarter u)| < Real.pi / 4) :
    kapaevAiryNormalizedLocalFrame a u =
      ActualAiry.airyNormalizedMatrix
        (ActualAiry.actualAiryModel (kapaevAiryCoordinate a u)) (kapaevAiryCoordinate a u) := by
  let z := kapaevAiryCoordinate a u
  let b := kapaevAiryPrefactorRoot a u
  let D : Mat2 := !![b⁻¹, 0; 0, b]
  have hm : airyScale a ≠ 0 := by
    intro h
    have hp := airyScale_re_pos ha
    rw [h, zero_re] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm) hu) (pow_ne_zero 2 hQ)
  have hGauge : D * branchGauge z = branchGauge u :=
    kapaevAiryPrefactor_matches_branchGauge ha u hu hQ hQuarter
  have hInverse : branchGaugeInv u * D = branchGaugeInv z := calc
    _ = branchGaugeInv u * (D * (branchGauge z * branchGaugeInv z)) := by
      rw [(branchGauge_inverse hz).2, mul_one]
    _ = branchGaugeInv u * (D * branchGauge z) * branchGaugeInv z := by
      simp only [mul_assoc]
    _ = _ := by rw [hGauge, (branchGauge_inverse hu).1, one_mul]
  have hPhaseEq : kapaevG a (u - 2 * (a : ℂ)) = -ActualAiry.airySaddlePhase z := by
    rw [kapaevG_eq_airy_phase ha u hPhase]
    change -(2 / 3 : ℂ) * branchRoot z ^ 3 = -((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))
    rw [branchRoot, ← Complex.cpow_mul_nat]
    norm_num
  change branchGaugeInv u * (D * ActualAiry.actualAiryModel z) *
    Matrix.diagonal ![exp (kapaevG a (u - 2 * (a : ℂ))),
      exp (-kapaevG a (u - 2 * (a : ℂ)))] = _
  rw [← mul_assoc (branchGaugeInv u), hInverse, hPhaseEq, neg_neg,
    branchGaugeInv_eq_airy_leading_inverse]
  rfl

private lemma arg_cpow_real_small {w : ℂ} (hw : w ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t < 1) : arg (w ^ (t : ℂ)) = t * arg w := by
  have him : (log w * (t : ℂ)).im = t * arg w := by simp [log_im, mul_comm]
  have hbound : |t * arg w| < Real.pi := by
    rw [abs_mul, abs_of_nonneg ht]
    calc
      t * |arg w| ≤ t * Real.pi := mul_le_mul_of_nonneg_left (abs_arg_le_pi w) ht
      _ < Real.pi := by nlinarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero hw, ← log_im, log_exp]
  · exact him
  · rw [him]
    exact (abs_lt.mp hbound).1
  · rw [him]
    exact (abs_lt.mp hbound).2.le

private lemma arg_mul_of_abs_sum_lt_pi {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : |arg v| + |arg w| < Real.pi) : arg (v * w) = arg v + arg w := by
  have hb := (abs_add_le (arg v) (arg w)).trans_lt h
  exact Complex.arg_mul hv hw ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2.le⟩

/-- The original coordinate and nonvanishing prefactor root are holomorphic across the disk. -/
theorem kapaevAiryCoordinate_analyticAt_disk {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hNorm : ‖u‖ < 5 * a) :
    AnalyticAt ℂ (kapaevAiryCoordinate a) u ∧
      AnalyticAt ℂ (kapaevAiryPrefactorRoot a) u ∧ kapaevAiryPrefactorRoot a u ≠ 0 := by
  let w : ℂ → ℂ := fun v => 1 - v / (5 * (a : ℂ))
  have h5 : 0 < 5 * a := by positivity
  have hDen : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
  have hRe : 0 < (w u).re := by
    change 0 < (1 - u / (5 * (a : ℂ))).re
    rw [hDen, div_eq_mul_inv, ← ofReal_inv, sub_re, one_re, re_mul_ofReal,
      ← div_eq_mul_inv, sub_pos, div_lt_iff₀ h5, one_mul]
    exact (re_le_norm u).trans_lt hNorm
  have hw : w u ≠ 0 := slitPlane_ne_zero (Or.inl hRe)
  have hW : AnalyticAt ℂ w u := analyticAt_const.sub analyticAt_id.div_const
  have hQ : AnalyticAt ℂ (airyCorrection a) u := hW.cpow analyticAt_const (Or.inl hRe)
  have hQ₀ : airyCorrection a u ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hw
  have hQRe : 0 < (airyCorrection a u).re := by
    have hArg : |arg (airyCorrection a u)| < Real.pi / 2 := by
      change |arg ((w u) ^ (1 / 3 : ℂ))| < Real.pi / 2
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
        arg_cpow_real_small hw (by norm_num) (by norm_num),
        abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ))]
      have hAbs := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe)
      linarith only [hAbs, Real.pi_pos]
    exact (abs_arg_lt_pi_div_two_iff.mp hArg).resolve_right hQ₀
  have hProd : 0 < (airyScale a * airyCorrection a u).re := by
    rw [airyScale, re_ofReal_mul]
    exact mul_pos (by positivity) hQRe
  refine ⟨(analyticAt_const.mul analyticAt_id).mul (hQ.pow 2),
    (analyticAt_const.mul hQ).cpow analyticAt_const (Or.inl hProd), ?_⟩
  exact branchRoot_ne_zero (slitPlane_ne_zero (Or.inl hProd))

private lemma abs_add_lt_of_opposite_sign {x y b : ℝ}
    (hx : |x| < b) (hy : |y| < b)
    (hs : (0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y)) :
    |x + y| < b := by
  rcases hs with ⟨hx₀, hy₀⟩ | ⟨hx₀, hy₀⟩
  all_goals
    obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- On the matching disk the Airy angle has an explicit signed shift of magnitude less than π/6. -/
theorem kapaevAiryCoordinate_arg_shift {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a) :
    let w := 1 - u / (5 * (a : ℂ))
    arg (kapaevAiryCoordinate a u) = arg u + (2 / 3 : ℝ) * arg w ∧
      |arg w| < Real.pi / 4 ∧
      ((0 ≤ arg u ∧ arg w ≤ 0) ∨ (arg u ≤ 0 ∧ 0 ≤ arg w)) := by
  intro w
  have h5 : 0 < 5 * a := by positivity
  have hDen : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
  have hDiv : u / (5 * (a : ℂ)) = u * (((5 * a)⁻¹ : ℝ) : ℂ) := by
    rw [hDen, div_eq_mul_inv, ofReal_inv]
  have hwRe : w.re = 1 - u.re / (5 * a) := by
    dsimp only [w]
    rw [hDiv, sub_re, one_re, re_mul_ofReal, div_eq_mul_inv]
  have hwIm : w.im = -(u.im / (5 * a)) := by
    dsimp only [w]
    rw [hDiv, sub_im, one_im, im_mul_ofReal, div_eq_mul_inv, zero_sub]
  have hRe : u.re / (5 * a) ≤ 1 / 5 := (div_le_iff₀ h5).mpr (by
    have h := (re_le_norm u).trans hNorm
    linarith only [h])
  have hIm : |u.im| / (5 * a) ≤ 1 / 5 := (div_le_iff₀ h5).mpr (by
    have h := (abs_im_le_norm u).trans hNorm
    linarith only [h])
  have hwRe_pos : 0 < w.re := by linarith only [hwRe, hRe]
  have hw : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hwRe_pos
    exact hwRe_pos.false
  have hAbs : |w.im| < w.re := by
    rw [hwIm, abs_neg, abs_div, abs_of_pos h5]
    linarith only [hwRe, hRe, hIm]
  have hHalf := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwRe_pos))
  have hTan : |Real.tan (arg w)| < 1 := by
    rw [tan_arg, abs_div, abs_of_pos hwRe_pos, div_lt_one hwRe_pos]
    exact hAbs
  have hPiPlus : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hPiMinus : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hArgI : arg w ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hHalf.1, hHalf.2]
  have hQuarter : |arg w| < Real.pi / 4 := by
    apply abs_lt.mpr
    constructor
    · by_contra! h
      have hT := Real.strictMonoOn_tan.monotoneOn hArgI hPiMinus h
      rw [Real.tan_neg, Real.tan_pi_div_four] at hT
      exact (abs_lt.mp hTan).1.not_ge hT
    · by_contra! h
      have hT := Real.strictMonoOn_tan.monotoneOn hPiPlus hArgI h
      rw [Real.tan_pi_div_four] at hT
      exact (abs_lt.mp hTan).2.not_ge hT
  have hOpp : (0 ≤ arg u ∧ arg w ≤ 0) ∨ (arg u ≤ 0 ∧ 0 ≤ arg w) := by
    rcases le_or_gt 0 u.im with h | h
    · have hW : w.im ≤ 0 := by rw [hwIm]; exact neg_nonpos.mpr (div_nonneg h h5.le)
      have hArg : arg w ≤ 0 := by
        rcases lt_or_eq_of_le hW with hp | hp
        · exact (arg_neg_iff.mpr hp).le
        · exact (arg_eq_zero_iff.mpr ⟨hwRe_pos.le, hp⟩).le
      exact Or.inl ⟨arg_nonneg_iff.mpr h, hArg⟩
    · have hW : 0 ≤ w.im := by
        rw [hwIm]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg h.le h5.le)
      exact Or.inr ⟨(arg_neg_iff.mpr h).le, arg_nonneg_iff.mpr hW⟩
  refine ⟨?_, hQuarter, hOpp⟩
  let d : ℂ := w ^ (2 / 3 : ℂ)
  have hD : d ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hw
  have hDArg : arg d = (2 / 3 : ℝ) * arg w := by
    simpa [d] using arg_cpow_real_small hw (t := 2 / 3) (by norm_num) (by norm_num)
  have hUArg : |arg u| < Real.pi :=
    abs_lt.mpr ⟨neg_pi_lt_arg u, arg_lt_pi_iff.mpr (hu.imp le_of_lt id)⟩
  have hSum : |arg u + arg d| < Real.pi := by
    rw [hDArg]
    apply abs_add_lt_of_opposite_sign hUArg
    · rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ))]
      linarith only [hQuarter, Real.pi_pos]
    · rcases hOpp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, mul_nonpos_of_nonneg_of_nonpos (by norm_num) h₂⟩
      · exact Or.inr ⟨h₁, mul_nonneg (by norm_num) h₂⟩
  have hArg := Complex.arg_mul (slitPlane_ne_zero hu) hD
    ⟨(abs_lt.mp hSum).1, (abs_lt.mp hSum).2.le⟩
  have hDValue : airyCorrection a u ^ 2 = d := by
    change (w ^ (1 / 3 : ℂ)) ^ 2 = w ^ (2 / 3 : ℂ)
    rw [← Complex.cpow_mul_nat]
    congr 1
    ring
  rw [kapaevAiryCoordinate, hDValue, mul_assoc, airyScale, ← ofReal_pow, arg_real_mul,
    hArg, hDArg]
  positivity

private lemma kapaevAiry_sector_branch_data_of_slit {a : ℝ} (ha : 0 < a)
    {u : ℂ} (hu : u ∈ slitPlane) (hNorm : ‖u‖ < 5 * a) :
    airyCorrection a u ≠ 0 ∧
      0 < (branchRoot u * airyCorrection a u).re ∧
      |arg (kapaevAiryPrefactorRoot a u * branchQuarter u)| < Real.pi / 4 := by
  let w : ℂ := 1 - u / (5 * (a : ℂ))
  have h5 : 0 < 5 * a := by positivity
  have hDen : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
  have hdiv : u / (5 * (a : ℂ)) = u * (((5 * a)⁻¹ : ℝ) : ℂ) := by
    rw [hDen, div_eq_mul_inv, ofReal_inv]
  have hwRe : 0 < w.re := by
    change 0 < (1 - u / (5 * (a : ℂ))).re
    rw [hdiv, sub_re, one_re, re_mul_ofReal, ← div_eq_mul_inv, sub_pos, div_lt_iff₀ h5, one_mul]
    exact (re_le_norm u).trans_lt hNorm
  have hwIm : w.im = -(u.im / (5 * a)) := by
    change (1 - u / (5 * (a : ℂ))).im = _
    rw [hdiv, sub_im, one_im, im_mul_ofReal, ← div_eq_mul_inv, zero_sub]
  have hw : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hwRe
    exact (lt_irrefl (0 : ℝ)) hwRe
  have hu₀ := slitPlane_ne_zero hu
  have hQ : airyCorrection a u ≠ 0 := cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.2 hw
  have hOpp : (0 ≤ arg u ∧ arg w ≤ 0) ∨ (arg u ≤ 0 ∧ 0 ≤ arg w) := by
    obtain h | h | h := lt_trichotomy u.im 0
    · have hpos : 0 < w.im := by rw [hwIm]; exact neg_pos.mpr (div_neg_of_neg_of_pos h h5)
      exact Or.inr ⟨(arg_neg_iff.mpr h).le, arg_nonneg_iff.mpr hpos.le⟩
    · have hw0 : w.im = 0 := by simp [hwIm, h]
      have harg0 : arg w = 0 := arg_eq_zero_iff.mpr ⟨hwRe.le, hw0⟩
      exact Or.inl ⟨arg_nonneg_iff.mpr h.ge, harg0.le⟩
    · have hwneg : w.im < 0 := by rw [hwIm]; exact neg_neg_of_pos (div_pos h h5)
      exact Or.inl ⟨arg_nonneg_iff.mpr h.le, (arg_neg_iff.mpr hwneg).le⟩
  have huBound : |arg u| < Real.pi := abs_lt.mpr
    ⟨neg_pi_lt_arg u, arg_lt_pi_iff.mpr (hu.imp le_of_lt id)⟩
  have hwBound := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwRe)
  have hqEq : arg (airyCorrection a u) = arg w / 3 := by
    change arg (w ^ (1 / 3 : ℂ)) = _
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      arg_cpow_real_small hw (by norm_num) (by norm_num)]
    ring
  have hrEq : arg (branchRoot u) = arg u / 2 := by
    rw [branchRoot, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      arg_cpow_real_small hu₀ (by norm_num) (by norm_num)]
    ring
  have htEq : arg (branchQuarter u) = arg u / 4 := by
    rw [branchQuarter, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      arg_cpow_real_small hu₀ (by norm_num) (by norm_num)]
    ring
  have hmReal : 0 < (6 * a) ^ (1 / 3 : ℝ) := by positivity
  have hm : airyScale a ≠ 0 := ofReal_ne_zero.mpr hmReal.ne'
  have hb : kapaevAiryPrefactorRoot a u ≠ 0 := branchRoot_ne_zero (mul_ne_zero hm hQ)
  have hbEq : arg (kapaevAiryPrefactorRoot a u) = arg w / 6 := by
    rw [kapaevAiryPrefactorRoot, branchRoot,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      arg_cpow_real_small (mul_ne_zero hm hQ) (by norm_num) (by norm_num),
      airyScale, arg_real_mul _ hmReal, hqEq]
    ring
  have hrArg : |arg (branchRoot u)| < Real.pi / 2 := by
    rw [hrEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hqArg : |arg (airyCorrection a u)| < Real.pi / 6 := by
    rw [hqEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have htArg : |arg (branchQuarter u)| < Real.pi / 4 := by
    rw [htEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hbArg : |arg (kapaevAiryPrefactorRoot a u)| < Real.pi / 12 := by
    rw [hbEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hr := branchRoot_ne_zero hu₀
  have ht := branchQuarter_ne_zero hu₀
  refine ⟨hQ, ?_, ?_⟩
  · have hProduct : |arg (branchRoot u * airyCorrection a u)| < Real.pi / 2 := by
      rw [arg_mul_of_abs_sum_lt_pi hr hQ (by linarith [Real.pi_pos])]
      apply abs_add_lt_of_opposite_sign hrArg (by linarith [Real.pi_pos])
      rw [hrEq, hqEq]
      rcases hOpp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨by positivity, by linarith⟩
      · exact Or.inr ⟨by linarith, by positivity⟩
    exact (abs_arg_lt_pi_div_two_iff.mp hProduct).resolve_right (mul_ne_zero hr hQ)
  · rw [arg_mul_of_abs_sum_lt_pi hb ht (by linarith [Real.pi_pos])]
    apply abs_add_lt_of_opposite_sign (by linarith [Real.pi_pos]) htArg
    rw [hbEq, htEq]
    rcases hOpp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr ⟨by linarith, by positivity⟩
    · exact Or.inl ⟨by positivity, by linarith⟩

/-- The original branch gauge and phase agree with their Airy expressions
throughout the original slit away from the turning point. -/
theorem kapaevAiryGaugeAndPhase_of_slit {a : ℝ} (ha : 0 < a)
    {u : ℂ} (hu : u ∈ slitPlane) (hNorm : ‖u‖ < 5 * a) :
    let z := kapaevAiryCoordinate a u
    let b := kapaevAiryPrefactorRoot a u
    ((!![b⁻¹, 0; 0, b] : Mat2) * branchGauge z = branchGauge u) ∧
      kapaevG a (u - 2 * (a : ℂ)) = -ActualAiry.airySaddlePhase z := by
  obtain ⟨hQ, hPhase, hQuarter⟩ := kapaevAiry_sector_branch_data_of_slit ha hu hNorm
  refine ⟨kapaevAiryPrefactor_matches_branchGauge ha u (slitPlane_ne_zero hu) hQ hQuarter, ?_⟩
  rw [kapaevG_eq_airy_phase ha u hPhase]
  change -(2 / 3 : ℂ) * branchRoot (kapaevAiryCoordinate a u) ^ 3 =
    -((2 / 3 : ℂ) * kapaevAiryCoordinate a u ^ (3 / 2 : ℂ))
  rw [branchRoot, ← Complex.cpow_mul_nat]
  norm_num

private lemma slitPlane_of_abs_arg_le_pi_div_two {u : ℂ} (hu : u ≠ 0)
    (hArg : |arg u| ≤ Real.pi / 2) : u ∈ slitPlane := by
  have hRe := abs_arg_le_pi_div_two_iff.mp hArg
  by_cases hi : u.im = 0
  · refine Or.inl (lt_of_le_of_ne hRe ?_)
    intro h
    exact hu (Complex.ext h.symm hi)
  · exact Or.inr hi

/-- The stated normalization holds throughout the original punctured
right sector within distance `5a` of the simple turning point. -/
theorem kapaevAiryNormalizedLocalFrame_eq_of_right_sector {a : ℝ} (ha : 0 < a)
    {u : ℂ} (hu : u ≠ 0) (hNorm : ‖u‖ < 5 * a) (hArg : |arg u| ≤ Real.pi / 2) :
    kapaevAiryNormalizedLocalFrame a u =
      ActualAiry.airyNormalizedMatrix
        (ActualAiry.actualAiryModel (kapaevAiryCoordinate a u)) (kapaevAiryCoordinate a u) := by
  obtain ⟨hQ, hPhase, hQuarter⟩ := kapaevAiry_sector_branch_data_of_slit ha
    (slitPlane_of_abs_arg_le_pi_div_two hu hArg) hNorm
  exact kapaevAiryNormalizedLocalFrame_eq ha u hu hQ hPhase hQuarter

/-- The cube of the original Airy coordinate is the exact turning polynomial. -/
theorem kapaevAiryCoordinate_cubed {a : ℝ} (ha : 0 < a) (u : ℂ) :
    kapaevAiryCoordinate a u ^ 3 = (36 / 25 : ℂ) * (u ^ 3 * (5 * (a : ℂ) - u) ^ 2) := by
  have hPower (w : ℂ) : (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by simp only [← pow_mul]
  rw [kapaevAiryCoordinate, mul_pow, mul_pow, hPower, hPower, airyScale_cubed ha,
    airyCorrection_cubed]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  ring

/-- The precise scale of the original Airy coordinate. -/
theorem norm_kapaevAiryCoordinate_cubed {a : ℝ} (ha : 0 < a) (u : ℂ) :
    ‖kapaevAiryCoordinate a u‖ ^ 3 =
      (6 * a) ^ 2 * ‖u‖ ^ 3 * ‖1 - u / (5 * (a : ℂ))‖ ^ 2 := by
  have hm : ‖airyScale a‖ ^ 3 = 6 * a := by
    rw [← norm_pow, airyScale_cubed ha, ← ofReal_ofNat, ← ofReal_mul,
      norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 6 * a)]
  have hQ : ‖airyCorrection a u‖ ^ 3 = ‖1 - u / (5 * (a : ℂ))‖ := by
    rw [← norm_pow, airyCorrection_cubed]
  rw [kapaevAiryCoordinate, norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ = (‖airyScale a‖ ^ 3) ^ 2 * ‖u‖ ^ 3 * (‖airyCorrection a u‖ ^ 3) ^ 2 := by ring
    _ = _ := by rw [hm, hQ]

/-- A scale lower bound valid on the entire inner turning-point disk. -/
theorem norm_kapaevAiryCoordinate_cubed_lower {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : ‖u‖ ≤ 5 * a / 2) :
    9 * a ^ 2 * ‖u‖ ^ 3 ≤ ‖kapaevAiryCoordinate a u‖ ^ 3 := by
  have h5 : 0 < 5 * a := by positivity
  have hDen : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
  have hd : ‖u / (5 * (a : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_div, hDen, norm_real, Real.norm_eq_abs, abs_of_pos h5, div_le_iff₀ h5]
    linarith
  have he : 1 / 2 ≤ ‖1 - u / (5 * (a : ℂ))‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (u / (5 * (a : ℂ)))
    simp only [norm_one] at h
    linarith
  have hf : (1 / 2 : ℝ) ^ 2 ≤ ‖1 - u / (5 * (a : ℂ))‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) he _
  rw [norm_kapaevAiryCoordinate_cubed ha]
  calc
    _ = (6 * a) ^ 2 * ‖u‖ ^ 3 * (1 / 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

/-- The actual local model in the lower right Airy cone matches the
original shifted normalization with its literal first coefficient. -/
theorem kapaevAiryLocalFrame_lower_right_error {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδw : δ < 2 * Real.pi / 3) {u : ℂ} (hu : u ≠ 0)
    (hNorm : ‖u‖ ≤ 5 * a / 2) (hArg : |arg u| ≤ Real.pi / 2)
    (hLarge : 1 ≤ 9 * a ^ 2 * ‖u‖ ^ 3)
    (hCone : kapaevAiryCoordinate a u ∈ ActualAiry.airyCone 1)
    (hLo : -Real.pi / 3 + δ ≤ arg (kapaevAiryCoordinate a u))
    (hHi : arg (kapaevAiryCoordinate a u) ≤ Real.pi - δ) :
    ‖kapaevAiryNormalizedLocalFrame a u -
        (1 + kapaevAiryCoordinate a u ^ (-3 / 2 : ℂ) •
          ActualAiry.airyFirstMatrixCoefficient)‖ ≤
      ActualAiry.airySectorErrorConstant δ / (9 * a ^ 2 * ‖u‖ ^ 3) := by
  let z := kapaevAiryCoordinate a u
  have hLower : 9 * a ^ 2 * ‖u‖ ^ 3 ≤ ‖z‖ ^ 3 :=
    norm_kapaevAiryCoordinate_cubed_lower ha hNorm
  have hz : 1 ≤ ‖z‖ := by
    by_contra! h
    have hp : ‖z‖ ^ 3 < 1 ^ 3 :=
      pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at hp
    exact hp.not_ge (hLarge.trans hLower)
  rw [kapaevAiryNormalizedLocalFrame_eq_of_right_sector ha hu (by linarith) hArg]
  apply (ActualAiry.actualAiryModel_one_valid_window hδ hδw hz hCone hLo hHi).trans
  have hzPow : ‖z‖ ^ (3 : ℝ) = ‖z‖ ^ (3 : ℕ) := Real.rpow_natCast _ 3
  rw [Real.rpow_neg (norm_nonneg z), hzPow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by linarith : 0 < 9 * a ^ 2 * ‖u‖ ^ 3) hLower)
    (ActualAiry.airySectorErrorConstant_pos δ).le

/-- A true open chart with the original Airy coordinate as its forward map. -/
theorem exists_kapaevAiryOpenPartialHomeomorph {a : ℝ} (ha : 0 < a) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = kapaevAiryCoordinate a ∧ 0 ∈ e.source := by
  have hA := analyticAt_kapaevAiryCoordinate_zero a
  have hn : deriv (kapaevAiryCoordinate a) 0 ≠ 0 := by
    rw [(hasDerivAt_kapaevAiryCoordinate_zero a).deriv]
    apply pow_ne_zero
    exact ofReal_ne_zero.mpr (by positivity : 0 < (6 * a) ^ (1 / 3 : ℝ)).ne'
  let i : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (.mk0 _ hn)
  have hfd : HasStrictFDerivAt (kapaevAiryCoordinate a) i.toContinuousLinearMap 0 :=
    hA.hasStrictDerivAt
  exact ⟨hfd.toOpenPartialHomeomorph _, rfl, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _⟩

theorem kapaevAiryPrefactorRoot_zero_ne_zero {a : ℝ} (ha : 0 < a) :
    kapaevAiryPrefactorRoot a 0 ≠ 0 := by
  unfold kapaevAiryPrefactorRoot
  rw [airyCorrection_at_zero, mul_one]
  exact branchRoot_ne_zero
    (ofReal_ne_zero.mpr (by positivity : 0 < (6 * a) ^ (1 / 3 : ℝ)).ne')

/-- The original Airy coordinate at any positive scale is a dilation of
the same original unit-scale coordinate, including its principal correction. -/
theorem kapaevAiryCoordinate_eq_scaled_unit {a : ℝ} (ha : 0 < a) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ u : ℂ,
      kapaevAiryCoordinate a u = d * kapaevAiryCoordinate 1 ((a : ℂ)⁻¹ * u) := by
  have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hScale (b : ℝ) (hb : 0 < b) : airyScale b ≠ 0 := by
    intro hz
    have hp := airyScale_re_pos hb
    rw [hz, zero_re] at hp
    linarith
  let d := airyScale a ^ 2 * (a : ℂ) / airyScale 1 ^ 2
  refine ⟨d, div_ne_zero (mul_ne_zero (pow_ne_zero 2 (hScale a ha)) ha₀)
    (pow_ne_zero 2 (hScale 1 (by norm_num))), fun u => ?_⟩
  have hCorrection : airyCorrection a u = airyCorrection 1 ((a : ℂ)⁻¹ * u) := by
    unfold airyCorrection
    simp only [ofReal_one, mul_one]
    congr 2
    field_simp [ha₀]
  rw [kapaevAiryCoordinate, kapaevAiryCoordinate, ← hCorrection]
  dsimp [d]
  field_simp [ha₀, hScale 1 (by norm_num)]

end WP.Analysis.PainleveKapaevSaddleActual
