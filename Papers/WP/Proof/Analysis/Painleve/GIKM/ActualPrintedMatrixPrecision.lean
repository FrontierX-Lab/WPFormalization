import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPhaseConeCauchy

/-! Genuine printed matrix precision on explicitly quantified strict phase subcones. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def diagonalSourceBudget (k : ℤ) (x : ℂ) (η : ℝ) : ℝ :=
  2 * diagonalResidualBound k x + phaseResidualBound k x * offDiagonalBudget k x η

lemma diagonalSourceBudget_nonneg (k : ℤ) (x : ℂ) {η : ℝ} (hη : 0 < η) :
    0 ≤ diagonalSourceBudget k x η := by
  have hd := diagonalResidualBound_nonneg k x
  have hL := phaseResidualBound_nonneg k x
  have ho := offDiagonalBudget_nonneg k x hη
  unfold diagonalSourceBudget
  positivity

lemma diagonal_source_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : VerticalDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) (i : Fin 2) :
    ‖(pulledPhaseResidual k x w * actualVerticalMatrix k x w) i i‖ ≤
      diagonalSourceBudget k x η * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  have hw0 : 0 < ‖(w : ℂ)‖ := zero_lt_one.trans_le hw1
  have hD := diagonalResidualBound_nonneg k x
  have hL := phaseResidualBound_nonneg k x
  have hO := offDiagonalBudget_nonneg k x hη
  have hR := pulledPhaseResidual_bound_slit (Or.inr (vertical_domain_im w).ne')
    (vertical_domain_size w)
  have hW : ‖actualVerticalMatrix k x w‖ ≤ 2 :=
    (actualVerticalMatrix k x).norm_coe_le_norm w |>.trans (actualVerticalMatrix_norm k x)
  have hp : (‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) * (‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) ≤
      ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
    rw [← Real.rpow_add hw0]
    apply Real.rpow_le_rpow_of_exponent_le hw1
    norm_num
  have hcore (a b : Fin 2) (hab : a ≠ b) :
      ‖(pulledPhaseResidual k x w * actualVerticalMatrix k x w) a a‖ ≤
        diagonalSourceBudget k x η * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
    have hmul : (pulledPhaseResidual k x w * actualVerticalMatrix k x w) a a =
        pulledPhaseResidual k x w a a * actualVerticalMatrix k x w a a +
          pulledPhaseResidual k x w a b * actualVerticalMatrix k x w b a := by
      fin_cases a <;> fin_cases b <;>
        simp_all [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have hWa : ‖actualVerticalMatrix k x w a a‖ ≤ 2 :=
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans hW
    have hRab : ‖pulledPhaseResidual k x w a b‖ ≤
        phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) :=
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans hR
    rw [hmul]
    calc
      _ ≤ ‖pulledPhaseResidual k x w a a * actualVerticalMatrix k x w a a‖ +
          ‖pulledPhaseResidual k x w a b * actualVerticalMatrix k x w b a‖ := norm_add_le _ _
      _ ≤ (diagonalResidualBound k x * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ)) * 2 +
          (phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) *
            (offDiagonalBudget k x η * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) := by
        rw [norm_mul, norm_mul]
        apply add_le_add
        · exact mul_le_mul (pulledPhaseResidual_diagonal_bound w a) hWa
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul hRab
            (actualVerticalMatrix_offdiagonal_cone_bound hη hη1 w hT hc hab.symm)
            (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg hL hO)
        dsimp [diagonalSourceBudget]
        nlinarith
  fin_cases i
  · exact hcore 0 1 (by decide)
  · exact hcore 1 0 (by decide)

def matrixEntryCLM (i j : Fin 2) : Mat2 →L[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

lemma matrix_integral_entry {f : ℝ → Mat2} {a : ℝ} (hf : IntegrableOn f (Ioi a))
    (i j : Fin 2) : (∫ s : ℝ in Ioi a, f s) i j = ∫ s : ℝ in Ioi a, f s i j := by
  exact ((matrixEntryCLM i j).integral_comp_comm hf).symm

lemma vertical_eight_fifths_integral {w : ℂ} (hw : 0 < w.im) :
    (∫ s : ℝ in Ioi 0, (s + w.im) ^ (-8 / 5 : ℝ)) =
      (5 / 3 : ℝ) * w.im ^ (-3 / 5 : ℝ) := by
  have hshift := integral_Ioi_translate (fun u : ℝ => u ^ (-8 / 5 : ℝ)) w.im
  rw [integral_Ioi_rpow_of_lt (by norm_num) hw] at hshift
  calc
    _ = -w.im ^ (1 + (-8 / 5 : ℝ)) / (1 + (-8 / 5 : ℝ)) := by
      simpa only [add_comm] using hshift
    _ = _ := by rw [show (1 + (-8 / 5 : ℝ)) = (-3 / 5 : ℝ) by norm_num]; ring

def diagonalTailBudget (k : ℤ) (x : ℂ) (η : ℝ) : ℝ :=
  (5 / 3 : ℝ) * diagonalSourceBudget k x η * η ^ (-3 / 5 : ℝ)

theorem actualVerticalMatrix_diagonal_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : VerticalDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) (i : Fin 2) :
    ‖(actualVerticalMatrix k x w - 1) i i‖ ≤
      diagonalTailBudget k x η * ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) := by
  have hB := diagonalSourceBudget_nonneg k x hη
  have hw0 : 0 < ‖(w : ℂ)‖ := (phaseConeThreshold_pos k x η).trans_le hT
  have hpoint {s : ℝ} (hs : 0 ≤ s) :
      ‖verticalGreenTerm k x (actualVerticalMatrix k x) w s i i‖ ≤
        diagonalSourceBudget k x η * (s + (w : ℂ).im) ^ (-8 / 5 : ℝ) := by
    have hsc := phaseCone_shift hη hη1 w hT hc hs
    rw [verticalGreenTerm, verticalConjugate_entry_norm]
    apply (diagonal_source_cone_bound hη hη1 (verticalShift k x w s) hsc.1 hsc.2 i).trans
    rw [verticalShift_eq w hs]
    apply mul_le_mul_of_nonneg_left _ hB
    exact Real.rpow_le_rpow_of_nonpos
      (by linarith [vertical_domain_im w] : 0 < s + (w : ℂ).im)
      (by simpa only [add_comm] using (vertical_norm_lower (vertical_domain_im w).le hs).2.2)
      (by norm_num)
  have hint : IntegrableOn (fun s : ℝ => diagonalSourceBudget k x η *
      (s + (w : ℂ).im) ^ (-8 / 5 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-8 / 5 : ℝ)) (m := (w : ℂ).im)
      (by norm_num) (by linarith [vertical_domain_im w])).const_mul _
  have hdiff : actualVerticalMatrix k x w - 1 =
      -(I • verticalGreenIntegral k x (actualVerticalMatrix k x) w) := by
    rw [actualVerticalMatrix_equation]
    change 1 - I • verticalGreenIntegral k x (actualVerticalMatrix k x) w - 1 = _
    abel
  rw [hdiff, Matrix.neg_apply, Matrix.smul_apply, norm_neg, norm_smul,
    Complex.norm_I, one_mul, verticalGreenIntegral,
    matrix_integral_entry (verticalGreenTerm_integrable (actualVerticalMatrix k x) w)]
  calc
    _ ≤ ∫ s : ℝ in Ioi 0, diagonalSourceBudget k x η *
        (s + (w : ℂ).im) ^ (-8 / 5 : ℝ) := by
      apply norm_integral_le_of_norm_le hint
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hpoint hs.le
    _ = diagonalSourceBudget k x η * ((5 / 3 : ℝ) *
        (w : ℂ).im ^ (-3 / 5 : ℝ)) := by
      rw [integral_const_mul, vertical_eight_fifths_integral (vertical_domain_im w)]
    _ ≤ diagonalSourceBudget k x η * ((5 / 3 : ℝ) *
        (η * ‖(w : ℂ)‖) ^ (-3 / 5 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5 / 3)
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hη hw0) hc (by norm_num)
    _ = _ := by rw [Real.mul_rpow hη.le (norm_nonneg _)]; dsimp [diagonalTailBudget]; ring

def wholeMatrixPrecisionBudget (k : ℤ) (x : ℂ) (η : ℝ) : ℝ :=
  1 + diagonalTailBudget k x η + offDiagonalBudget k x η

lemma wholeMatrixPrecisionBudget_pos (k : ℤ) (x : ℂ) {η : ℝ} (hη : 0 < η) :
    0 < wholeMatrixPrecisionBudget k x η := by
  have hD := diagonalSourceBudget_nonneg k x hη
  have hO := offDiagonalBudget_nonneg k x hη
  have hp := Real.rpow_nonneg hη.le (-3 / 5 : ℝ)
  unfold wholeMatrixPrecisionBudget diagonalTailBudget
  positivity

theorem actualVerticalMatrix_precision_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : VerticalDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) :
    ‖actualVerticalMatrix k x w - 1‖ ≤
      wholeMatrixPrecisionBudget k x η * ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) := by
  have hD : 0 ≤ diagonalTailBudget k x η := by
    have hd := diagonalSourceBudget_nonneg k x hη
    unfold diagonalTailBudget
    positivity
  have hO := offDiagonalBudget_nonneg k x hη
  have hbigD : diagonalTailBudget k x η ≤ wholeMatrixPrecisionBudget k x η := by
    unfold wholeMatrixPrecisionBudget
    linarith
  have hbigO : offDiagonalBudget k x η ≤ wholeMatrixPrecisionBudget k x η := by
    unfold wholeMatrixPrecisionBudget
    linarith
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  apply (Matrix.norm_le_iff (mul_nonneg (wholeMatrixPrecisionBudget_pos k x hη).le
    (Real.rpow_nonneg (norm_nonneg _) _))).mpr
  intro i j
  by_cases hij : i = j
  · subst j
    exact (actualVerticalMatrix_diagonal_cone_bound hη hη1 w hT hc i).trans
      (mul_le_mul_of_nonneg_right hbigD (Real.rpow_nonneg (norm_nonneg _) _))
  · have heq : (actualVerticalMatrix k x w - 1) i j = actualVerticalMatrix k x w i j := by
      simp [Matrix.sub_apply, hij]
    rw [heq]
    apply (actualVerticalMatrix_offdiagonal_cone_bound hη hη1 w hT hc hij).trans
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num : (-6 / 5 : ℝ) ≤ -3 / 5)) hO).trans
    exact mul_le_mul_of_nonneg_right hbigO (Real.rpow_nonneg (norm_nonneg _) _)

/-- Exactly Kapaev's printed first TWO coefficients, with the original H and y. -/
def printedSecondPolynomial (k : ℤ) (x lam : ℂ) : Mat2 :=
  1 - (branchRoot lam)⁻¹ • (actualKapaevH k x • sigma3) +
    lam⁻¹ • (((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
      (actualKapaevY k x / 2) • sigma1)

lemma printedSecondPolynomial_eq_coefficients (k : ℤ) (x lam : ℂ) :
    printedSecondPolynomial k x lam = 1 +
      (branchRoot lam)⁻¹ • infinityFCoefficient k x 0 +
      (branchRoot lam ^ 2)⁻¹ • infinityFCoefficient k x 1 := by
  have hf : infinityFCoefficient k x 0 = -actualKapaevH k x • sigma3 := rfl
  simp only [printedSecondPolynomial, hf, branchRoot_sq,
    infinityFCoefficient_printed_second, neg_smul, smul_neg, sub_eq_add_neg]

lemma infinityF5_printed_remainder_bound {k : ℤ} {x lam : ℂ}
    (ht : 1 ≤ ‖branchRoot lam‖) :
    ‖infinityF5 k x lam - printedSecondPolynomial k x lam‖ ≤
      infinityFBound k x / ‖branchRoot lam‖ ^ 3 := by
  let a : Fin 5 → Mat2 := fun r => if r.val < 2 then 0 else infinityFCoefficient k x r
  have heq : infinityF5 k x lam - printedSecondPolynomial k x lam =
      ∑ r : Fin 5, (branchRoot lam ^ (r.val + 1))⁻¹ • a r := by
    rw [printedSecondPolynomial_eq_coefficients]
    simp only [infinityF5, Fin.sum_univ_succ]
    simp [a]
    module
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r : Fin 5, ‖infinityFCoefficient k x r‖ / ‖branchRoot lam‖ ^ 3 := by
      apply Finset.sum_le_sum
      intro r _
      by_cases hr : r.val < 2
      · simp only [a, hr, ite_true, smul_zero, norm_zero]
        positivity
      · simp only [a, hr, ite_false, norm_smul, norm_inv, norm_pow]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _)
          (pow_pos (zero_lt_one.trans_le ht) 3) (pow_le_pow_right₀ ht (by omega))
    _ = _ := by rw [← Finset.sum_div]; rfl

lemma printed_normalization_eq (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    branchGaugeInv (actualPhaseInverse x w) * actualEntireMatrix k x (actualPhaseInverse x w) *
      phaseDiagonal (-(w : ℂ)) =
        infinityF5 k x (actualPhaseInverse x w) * actualVerticalMatrix k x w := by
  rw [actualEntireMatrix_matches, actualPhaseMatrix, actualGF, verticalAmbient_apply]
  calc
    _ = (branchGaugeInv (actualPhaseInverse x w) * branchGauge (actualPhaseInverse x w)) *
        infinityF5 k x (actualPhaseInverse x w) * actualVerticalMatrix k x w *
          (phaseDiagonal w * phaseDiagonal (-(w : ℂ))) := by noncomm_ring
    _ = _ := by
      rw [(branchGauge_inverse (slitPlane_ne_zero (verticalPhase_slit w))).1,
        (phaseDiagonal_inverse w).1, one_mul, mul_one]

lemma inverse_phase_precision_conversion {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) ≤
      (8 * (5 / 4 : ℝ) ^ (3 / 5 : ℝ)) / ‖branchRoot (actualPhaseInverse x w)‖ ^ 3 := by
  have hr := phaseInverse_annular_ready (vertical_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (vertical_domain_im w).ne'
  have ht : 0 < ‖phaseRoot x w‖ := zero_lt_one.trans hr.2.2.1
  have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hroot := (phaseRoot_norm_bounds hr.1).2
  rw [actualPhaseInverse_root_slit hs hr.1]
  apply (le_div_iff₀ (pow_pos ht 3)).mpr
  calc
    _ ≤ ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) * (2 * ‖phaseScale (w : ℂ)‖) ^ 3 := by
      gcongr
    _ = _ := by
      rw [mul_pow, phaseScale_norm_power (w : ℂ) 3,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg _)]
      have hp : ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) * ‖(w : ℂ)‖ ^ (3 / 5 : ℝ) = 1 := by
        rw [← Real.rpow_add hw0]
        norm_num
      calc
        _ = 8 * (5 / 4 : ℝ) ^ (3 / 5 : ℝ) *
            (‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) * ‖(w : ℂ)‖ ^ (3 / 5 : ℝ)) := by ring
        _ = _ := by rw [hp, mul_one]

/-- Printed (2.13) precision for the SAME entire frame on the EXPLICIT strict phase subcone. -/
theorem exists_actual_printed_second_precision (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ w : VerticalDomain k x,
      T ≤ ‖(w : ℂ)‖ → η * ‖(w : ℂ)‖ ≤ (w : ℂ).im →
      ‖branchGaugeInv (actualPhaseInverse x w) * actualEntireMatrix k x (actualPhaseInverse x w) *
        phaseDiagonal (-(w : ℂ)) - printedSecondPolynomial k x (actualPhaseInverse x w)‖ ≤
          C * ‖actualPhaseInverse x w‖ ^ (-3 / 2 : ℝ) := by
  let P := wholeMatrixPrecisionBudget k x η
  let K := 8 * (5 / 4 : ℝ) ^ (3 / 5 : ℝ)
  let C := 1 + infinityFBound k x + 3 * P * K
  have hP : 0 < P := wholeMatrixPrecisionBudget_pos k x hη
  have hK : 0 < K := by dsimp [K]; positivity
  have hF := infinityFBound_nonneg k x
  refine ⟨C, phaseConeThreshold k x η, by dsimp [C]; positivity,
    phaseConeThreshold_pos k x η, ?_⟩
  intro w hT hc
  have hr := phaseInverse_annular_ready (vertical_domain_size w)
  have ht := (infinityTail_large hr.2.1).1
  have hnormF := (infinityF5_tail_precision hr.2.1).2.2
  have hW := actualVerticalMatrix_precision_cone_bound hη hη1 w hT hc
  have hRem := infinityF5_printed_remainder_bound (k := k) (x := x) ht
  have hconv := inverse_phase_precision_conversion w
  rw [printed_normalization_eq]
  have heq : infinityF5 k x (actualPhaseInverse x w) * actualVerticalMatrix k x w -
      printedSecondPolynomial k x (actualPhaseInverse x w) =
      infinityF5 k x (actualPhaseInverse x w) * (actualVerticalMatrix k x w - 1) +
        (infinityF5 k x (actualPhaseInverse x w) -
          printedSecondPolynomial k x (actualPhaseInverse x w)) := by noncomm_ring
  rw [heq]
  calc
    _ ≤ ‖infinityF5 k x (actualPhaseInverse x w) * (actualVerticalMatrix k x w - 1)‖ +
        ‖infinityF5 k x (actualPhaseInverse x w) -
          printedSecondPolynomial k x (actualPhaseInverse x w)‖ := norm_add_le _ _
    _ ≤ 3 * P * ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) +
        infinityFBound k x / ‖branchRoot (actualPhaseInverse x w)‖ ^ 3 := by
      apply add_le_add _ hRem
      apply (mat2_norm_mul_le _ _).trans
      calc
        _ ≤ 2 * (3 / 2) * (P * ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ)) := by gcongr
        _ = _ := by ring
    _ ≤ (3 * P * K + infinityFBound k x) /
        ‖branchRoot (actualPhaseInverse x w)‖ ^ 3 := by
      have hh := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 3 * P)
      convert! add_le_add_right hh
        (infinityFBound k x / ‖branchRoot (actualPhaseInverse x w)‖ ^ 3) using 1 <;> ring
    _ ≤ C * ‖actualPhaseInverse x w‖ ^ (-3 / 2 : ℝ) := by
      rw [div_eq_mul_inv, branchRoot_norm_inv_cube]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
      dsimp [C]
      linarith

/-- Printed (2.3), on the SAME explicitly restricted phase subcone, follows with its H term. -/
theorem exists_actual_printed_first_precision (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ w : VerticalDomain k x,
      T ≤ ‖(w : ℂ)‖ → η * ‖(w : ℂ)‖ ≤ (w : ℂ).im →
      ‖branchGaugeInv (actualPhaseInverse x w) * actualEntireMatrix k x (actualPhaseInverse x w) *
        phaseDiagonal (-(w : ℂ)) -
          (1 - (branchRoot (actualPhaseInverse x w))⁻¹ • (actualKapaevH k x • sigma3))‖ ≤
            C * ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) := by
  obtain ⟨C, T, hC, hT, hsecond⟩ := exists_actual_printed_second_precision k hx η hη hη1
  let B : Mat2 := ((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
    (actualKapaevY k x / 2) • sigma1
  refine ⟨C + ‖B‖, T, by linarith [norm_nonneg B], hT, ?_⟩
  intro w hw hc
  have hsec := hsecond w hw hc
  have ht := (infinityTail_large
    (phaseInverse_annular_ready (vertical_domain_size w)).2.1).1
  have hnorm : 1 ≤ ‖actualPhaseInverse x w‖ := by
    have hh := branchRoot_norm_sq (actualPhaseInverse x w)
    nlinarith
  have hp : ‖actualPhaseInverse x w‖ ^ (-3 / 2 : ℝ) ≤
      ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnorm (by norm_num)
  have heq : branchGaugeInv (actualPhaseInverse x w) *
      actualEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) -
        (1 - (branchRoot (actualPhaseInverse x w))⁻¹ • (actualKapaevH k x • sigma3)) =
      (branchGaugeInv (actualPhaseInverse x w) *
        actualEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) -
          printedSecondPolynomial k x (actualPhaseInverse x w)) +
        (actualPhaseInverse x w)⁻¹ • B := by
    dsimp [printedSecondPolynomial, B]
    abel
  rw [heq]
  calc
    _ ≤ ‖branchGaugeInv (actualPhaseInverse x w) *
        actualEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) -
          printedSecondPolynomial k x (actualPhaseInverse x w)‖ +
        ‖(actualPhaseInverse x w)⁻¹ • B‖ := norm_add_le _ _
    _ ≤ C * ‖actualPhaseInverse x w‖ ^ (-3 / 2 : ℝ) +
        ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) * ‖B‖ := by
      rw [norm_smul, norm_inv, Real.rpow_neg_one]
      exact add_le_add hsec le_rfl
    _ ≤ C * ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) +
        ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) * ‖B‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hp hC.le) le_rfl
    _ = _ := by ring

end WP.Analysis.PainleveVerticalActual
