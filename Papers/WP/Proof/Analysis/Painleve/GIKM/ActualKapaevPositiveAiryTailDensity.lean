import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTail
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCauchy

/-! The literal phase-factored jump on the finite positive Airy segment. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set Matrix PainleveKapaevActual PainleveInfinityActual
open PainlevePhaseInverseActual
open scoped Matrix.Norms.Elementwise

abbrev kapaevPositiveAiryTailMeasure (ρ : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 (3 - ρ))

abbrev KapaevPositiveAiryTailL2 (ρ : ℝ) : Type := Lp ℂ 2 (kapaevPositiveAiryTailMeasure ρ)

/-- The analytic half phase on the positive Airy segment. -/
def kapaevPositiveAiryTailHalfPhase (a ρ s : ℝ) : ℂ :=
  exp (kapaevG a (kapaevPositiveAiryTailPoint a ρ s))

/-- The positive jump after factoring out one copy of the half phase. -/
def kapaevPositiveAiryTailResidualEntry (a ρ : ℝ) (i j : Fin 2) (s : ℝ) : ℂ :=
  (I / 2 * kapaevShiftedUpperMatrix ((a * (ρ + s) : ℝ) : ℂ) i j) *
    kapaevPositiveAiryTailHalfPhase a ρ s

private lemma measurable_kapaevPositiveAiryTailResidualEntry (a ρ : ℝ) (i j : Fin 2) :
    Measurable (kapaevPositiveAiryTailResidualEntry a ρ i j) := by
  have hP : Measurable (kapaevPositiveAiryTailHalfPhase a ρ) := by
    unfold kapaevPositiveAiryTailHalfPhase kapaevG kapaevPositiveAiryTailPoint
    fun_prop
  unfold kapaevPositiveAiryTailResidualEntry kapaevShiftedUpperMatrix branchRoot
  fin_cases i <;> fin_cases j <;>
    simp only [one_div, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_neg, mul_one, neg_mul,
      measurable_neg_iff] <;> fun_prop

private lemma norm_kapaevShiftedUpperMatrix_of_real_le {a r : ℝ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hR : r ≤ 3 * a) : ‖kapaevShiftedUpperMatrix (r : ℂ)‖ ≤ 3 * a := by
  have hr₀ := zero_lt_one.trans_le hr
  have hrSq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr₀.le
  have hR' : branchRoot (r : ℂ) = (Real.sqrt r : ℂ) := by
    rw [← hrSq, branchRoot_square_of_re_pos (by simpa only [ofReal_re] using Real.sqrt_pos.mpr hr₀)]
  have hUp : Real.sqrt r ≤ 3 * a := by
    have hS := Real.sq_sqrt hr₀.le
    have hMul := mul_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr hr)) (Real.sqrt_nonneg r)
    nlinarith only [hS, hMul, hR]
  have hDn : (Real.sqrt r)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hr)
  unfold kapaevShiftedUpperMatrix
  rw [hR']
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · change ‖(1 : ℂ)‖ ≤ _
    simpa only [norm_one] using (by linarith only [ha] : (1 : ℝ) ≤ 3 * a)
  · change ‖-(Real.sqrt r : ℂ)‖ ≤ _
    rwa [norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · change ‖(Real.sqrt r : ℂ)⁻¹‖ ≤ _
    rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hDn.trans (by linarith only [ha])
  · change ‖(-1 : ℂ)‖ ≤ _
    simpa only [norm_neg, norm_one] using (by linarith only [ha] : (1 : ℝ) ≤ 3 * a)

theorem norm_kapaevPositiveAiryTailResidualEntry_exp_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 (3 - ρ)) :
    ‖kapaevPositiveAiryTailResidualEntry a ρ i j s‖ ≤ ((1 : ℝ) / 2 * (3 * a)) * Real.exp (-(8 / 5 : ℝ) * a) := by
  have ha := h.positiveScale
  let r := a * (ρ + s)
  have hr : 1 ≤ r := h.physicalRadius.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.1.le) h.positiveScale.le)
  have hEnd : r ≤ 3 * a :=
    (mul_le_mul_of_nonneg_left (show ρ + s ≤ 3 by linarith only [hs.2])
      h.positiveScale.le).trans_eq (by ring)
  have hE : ‖kapaevPositiveAiryTailHalfPhase a ρ s‖ ≤ Real.exp (-(8 / 5 : ℝ) * a) := by
    rw [kapaevPositiveAiryTailHalfPhase, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (kapaevG_re_on_positiveAiryTail_le (zero_lt_one.trans_le hr) hEnd).trans ?_
    have hPow : 1 ≤ Real.sqrt r ^ 3 := one_le_pow₀ (Real.one_le_sqrt.mpr hr)
    simpa only [mul_one, mul_assoc] using
      mul_le_mul_of_nonpos_left hPow
        (by linarith only [h.positiveScale] : -(8 / 5 : ℝ) * a ≤ 0)
  have hM := (Matrix.norm_entry_le_entrywise_sup_norm
    (kapaevShiftedUpperMatrix (r : ℂ)) (i := i) (j := j)).trans
    (norm_kapaevShiftedUpperMatrix_of_real_le h.large hr hEnd)
  rw [kapaevPositiveAiryTailResidualEntry, norm_mul, norm_mul, norm_div, Complex.norm_I,
    Complex.norm_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hE (norm_nonneg _) (by positivity)

theorem norm_kapaevPositiveAiryTailResidualEntry_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 (3 - ρ)) :
    ‖kapaevPositiveAiryTailResidualEntry a ρ i j s‖ ≤ (75 / 32 : ℝ) / a := by
  have ha := h.positiveScale
  have hInv : Real.exp (-(8 / 5 : ℝ) * a) ≤ (25 / 16 : ℝ) * (a ^ 2)⁻¹ := by
    have hs₀ : (4 / 5 : ℝ) * a ≤ Real.exp ((4 / 5 : ℝ) * a) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hs₁ := inv_anti₀ (by positivity : 0 < (4 / 5 : ℝ) * a) hs₀
    rw [← Real.exp_neg] at hs₁
    have hs₂ := pow_le_pow_left₀ (Real.exp_pos _).le hs₁ 2
    rw [pow_two (Real.exp _), ← Real.exp_add, inv_pow, mul_pow] at hs₂
    calc
      _ = Real.exp ( -((4 / 5 : ℝ) * a) + -((4 / 5 : ℝ) * a)) := by congr 1; ring
      _ ≤ _ := hs₂
      _ = _ := by rw [mul_inv]; norm_num
  calc
    _ ≤ ((1 : ℝ) / 2 * (3 * a)) * Real.exp (-(8 / 5 : ℝ) * a) :=
      norm_kapaevPositiveAiryTailResidualEntry_exp_le h i j hs
    _ ≤ ((1 : ℝ) / 2 * (3 * a)) * ((25 / 16 : ℝ) * (a ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by field_simp [h.positiveScale.ne']; ring

/-- The original positive residual decays faster than the inverse-square matching error. -/
theorem norm_kapaevPositiveAiryTailResidualEntry_quadratic_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (i j : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 (3 - ρ)) :
    ‖kapaevPositiveAiryTailResidualEntry a ρ i j s‖ ≤ (10125 / 1024 : ℝ) / a ^ 2 := by
  let t := (8 / 15 : ℝ) * a
  have ha := h.positiveScale
  have ht : 0 < t := by dsimp only [t]; positivity
  have hExp : t ≤ Real.exp t := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := pow_le_pow_left₀ (Real.exp_pos (-t)).le
    (show Real.exp (-t) ≤ t⁻¹ by rw [Real.exp_neg]; exact inv_anti₀ ht hExp) 3
  rw [← Real.exp_nat_mul, inv_pow] at hh
  have hT : (3 : ℝ) * -t = -(8 / 5 : ℝ) * a := by dsimp only [t]; ring
  rw [Nat.cast_ofNat, hT] at hh
  calc
    _ ≤ ((1 : ℝ) / 2 * (3 * a)) * Real.exp (-(8 / 5 : ℝ) * a) :=
      norm_kapaevPositiveAiryTailResidualEntry_exp_le h i j hs
    _ ≤ ((1 : ℝ) / 2 * (3 * a)) * (t ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by dsimp only [t]; field_simp [ha.ne']; ring

private lemma kapaevPositiveAiryTailResidualEntry_memLp {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) : MemLp (kapaevPositiveAiryTailResidualEntry a ρ i j) 2
      (kapaevPositiveAiryTailMeasure ρ) := by
  have hM : AEStronglyMeasurable (kapaevPositiveAiryTailResidualEntry a ρ i j)
      (kapaevPositiveAiryTailMeasure ρ) :=
    (measurable_kapaevPositiveAiryTailResidualEntry a ρ i j).aestronglyMeasurable
  exact MemLp.of_bound hM ((75 / 32 : ℝ) / a)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs =>
      norm_kapaevPositiveAiryTailResidualEntry_le h i j hs)

/-- The original positive Airy jump as an L² density on its finite segment. -/
def kapaevPositiveAiryTailResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) : KapaevPositiveAiryTailL2 ρ :=
  (kapaevPositiveAiryTailResidualEntry_memLp h i j).toLp _

theorem kapaevPositiveAiryTailResidualDensity_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) :
    (kapaevPositiveAiryTailResidualDensity h i j : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      kapaevPositiveAiryTailResidualEntry a ρ i j :=
  (kapaevPositiveAiryTailResidualEntry_memLp h i j).coeFn_toLp

end WP.Analysis.PainleveKapaevSaddleActual
