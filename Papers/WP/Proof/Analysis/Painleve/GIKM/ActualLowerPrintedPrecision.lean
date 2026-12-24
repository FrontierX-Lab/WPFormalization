import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeInverse

/-! Printed precision for the SAME lower frame, using its actual negative-direction integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual
open PainleveRayColumnActual PainleveVerticalActual
open scoped Topology NNReal Matrix.Norms.Elementwise

theorem lowerResidual_diagonal_bound {k : ℤ} {x : ℂ} (w : LowerDomain k x)
    (i : Fin 2) : ‖pulledPhaseResidual k x w i i‖ ≤
      diagonalResidualBound k x * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
  have hr := phaseInverse_annular_ready (lower_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (neg_ne_zero.mp (lower_domain_im w).ne')
  have ht : 0 < ‖phaseRoot x w‖ := zero_lt_one.trans hr.2.2.1
  have hu : 0 < ‖phaseScale (w : ℂ)‖ :=
    norm_pos_iff.mpr (phaseScale_ne_zero (slitPlane_ne_zero hs))
  have hlow := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  have hInv : ‖deriv (actualPhaseInverse x) w‖ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ := by
    rw [(actualPhaseInverse_hasDerivAt_slit hs hr.1).deriv, norm_inv]
    exact inv_anti₀ (pow_pos ht 3) hlow
  have hR := infinityR5_diagonal_bound (slitPlane_ne_zero (lowerPhase_slit w)) hr.2.1 i
  rw [actualPhaseInverse_root_slit hs hr.1] at hR
  let D : ℝ := (3 + 2 * infinityFBound k x) * infinityEBound k x
  have hD : 0 ≤ D := by
    have hF := infinityFBound_nonneg k x
    have hE := infinityEBound_nonneg k x
    dsimp [D]
    positivity
  have hb : ‖pulledPhaseResidual k x w i i‖ ≤ D / ‖phaseRoot x w‖ ^ 8 := by
    rw [pulledPhaseResidual, Matrix.smul_apply, norm_smul]
    calc
      _ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ * (D / ‖phaseRoot x w‖ ^ 5) :=
        mul_le_mul hInv hR (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hroots := phaseRoot_norm_bounds hr.1
  have h8 : ‖phaseScale (w : ℂ)‖ ^ 8 ≤ 256 * ‖phaseRoot x w‖ ^ 8 := by
    calc
      _ ≤ (2 * ‖phaseRoot x w‖) ^ 8 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 8
      _ = _ := by ring
  have hb2 : ‖pulledPhaseResidual k x w i i‖ ≤
      256 * D / ‖phaseScale (w : ℂ)‖ ^ 8 := by
    apply hb.trans
    apply (div_le_div_iff₀ (pow_pos ht 8) (pow_pos hu 8)).mpr
    nlinarith [mul_nonneg hD (sub_nonneg.mpr h8)]
  have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hpow : (‖phaseScale (w : ℂ)‖ ^ 8)⁻¹ =
      (5 / 4 * ‖(w : ℂ)‖) ^ (-8 / 5 : ℝ) := by
    rw [phaseScale_norm_power (w : ℂ) 8,
      show (-8 / 5 : ℝ) = -(8 / 5 : ℝ) by ring,
      Real.rpow_neg (by positivity : 0 ≤ 5 / 4 * ‖(w : ℂ)‖)]
    norm_num
  calc
    _ ≤ 256 * D * (‖phaseScale (w : ℂ)‖ ^ 8)⁻¹ := by
      simpa only [div_eq_mul_inv] using hb2
    _ = 256 * D * (5 / 4 * ‖(w : ℂ)‖) ^ (-8 / 5 : ℝ) := by rw [hpow]
    _ ≤ 256 * D * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hw0 (by nlinarith [norm_nonneg (w : ℂ)]) (by norm_num))
        (mul_nonneg (by norm_num) hD)
    _ = _ := by dsimp [D, diagonalResidualBound]; ring

lemma lowerCone_ball {k : ℤ} {x : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (w : LowerDomain k x) (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) :
    closedBall (w : ℂ) (η * ‖(w : ℂ)‖ / 4) ⊆ lowerHolomorphicDomain k x ∧
      ∀ u ∈ closedBall (w : ℂ) (η * ‖(w : ℂ)‖ / 4), ‖(w : ℂ)‖ / 2 ≤ ‖u‖ := by
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  have hlarge : 4 * (verticalRadius k x + 1) ≤ η * ‖(w : ℂ)‖ := by
    have hd := (le_max_right _ _).trans hT
    exact (div_le_iff₀ hη).mp hd |>.trans_eq (mul_comm _ _)
  have hr : η * ‖(w : ℂ)‖ / 4 ≤ ‖(w : ℂ)‖ / 4 := by
    nlinarith [norm_nonneg (w : ℂ)]
  constructor
  · intro u hu
    have hdist : ‖u - (w : ℂ)‖ ≤ η * ‖(w : ℂ)‖ / 4 := by
      simpa only [mem_closedBall, dist_eq_norm] using hu
    have hi := (abs_im_le_norm (u - (w : ℂ))).trans hdist
    rw [Complex.sub_im] at hi
    have hR := (verticalRadius_bounds k x).1
    change verticalRadius k x < -u.im
    linarith [(le_abs_self _).trans hi]
  · intro u hu
    have hdist : ‖(w : ℂ) - u‖ ≤ η * ‖(w : ℂ)‖ / 4 := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hu
    have hnorm := norm_sub_norm_le (w : ℂ) u
    linarith

lemma lowerCone_shift {k : ℤ} {x : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (w : LowerDomain k x) (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) {s : ℝ} (hs : 0 ≤ s) :
    phaseConeThreshold k x η ≤ ‖(lowerShift k x w s : ℂ)‖ ∧
      η * ‖(lowerShift k x w s : ℂ)‖ ≤ -(lowerShift k x w s : ℂ).im := by
  rw [lowerShift_eq w hs]
  refine ⟨hT.trans (lower_norm_lower (lower_domain_im w).le hs).1, ?_⟩
  have hn := norm_sub_le (w : ℂ) ((s : ℂ) * I)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Complex.norm_I, mul_one] at hn
  have hp := mul_le_mul_of_nonneg_left hn hη.le
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]
  nlinarith


theorem actualLowerMatrix_deriv_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : LowerDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) :
    ‖deriv (lowerAmbient k x (actualLowerMatrix k x)) (w : ℂ)‖ ≤
      (192 * phaseResidualBound k x / η) * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
  let f : ℂ → Mat2 := fun u => lowerAmbient k x (actualLowerMatrix k x) u - 1
  let r : ℝ := η * ‖(w : ℂ)‖ / 4
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  have hw0 : 0 < ‖(w : ℂ)‖ := zero_lt_one.trans_le hw1
  have hr : 0 < r := by dsimp [r]; positivity
  have hb := lowerCone_ball hη hη1 w hT hc
  have hhol : DifferentiableOn ℂ f (lowerHolomorphicDomain k x) :=
    (actualLowerMatrix_holomorphic k x).sub (differentiableOn_const _)
  have hbound : ∀ u ∈ sphere (w : ℂ) r,
      ‖f u‖ ≤ 48 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
    intro u hu
    have hmem := hb.1 (sphere_subset_closedBall hu)
    let v : LowerDomain k x := ⟨u, hmem⟩
    have hn := hb.2 u (sphere_subset_closedBall hu)
    change ‖lowerAmbient k x (actualLowerMatrix k x) (v : ℂ) - 1‖ ≤ _
    rw [lowerAmbient_apply]
    calc
      _ ≤ 24 * phaseResidualBound k x * ‖u‖ ^ (-1 / 5 : ℝ) :=
        actualLowerMatrix_tail_bound k x v
      _ ≤ 24 * phaseResidualBound k x * (‖(w : ℂ)‖ / 2) ^ (-1 / 5 : ℝ) := by
        apply mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hn (by norm_num))
        exact mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (half_norm_rpow_bound (norm_nonneg (w : ℂ)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (phaseResidualBound_nonneg k x))
        convert! hh using 1; ring
  have hD := Complex.norm_cderiv_le hr hbound
  rw [Complex.cderiv_eq_deriv (lowerHolomorphicDomain_isOpen k x) hhol hr hb.1] at hD
  change ‖deriv (fun u => lowerAmbient k x (actualLowerMatrix k x) u - 1) (w : ℂ)‖ ≤ _ at hD
  rw [deriv_sub_const] at hD
  apply hD.trans_eq
  have hp : ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) / ‖(w : ℂ)‖ =
      ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
    calc
      _ = ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) / ‖(w : ℂ)‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖(w : ℂ)‖ ^ ((-1 / 5 : ℝ) - 1) := (Real.rpow_sub hw0 _ _).symm
      _ = _ := by congr 1; norm_num
  rw [← hp]
  dsimp [r]
  field_simp [hη.ne', hw0.ne']
  ring


theorem actualLowerMatrix_offdiagonal_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : LowerDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) {i j : Fin 2} (hij : i ≠ j) :
    ‖actualLowerMatrix k x w i j‖ ≤
      offDiagonalBudget k x η * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
  let D := deriv (lowerAmbient k x (actualLowerMatrix k x)) (w : ℂ)
  let S := pulledPhaseResidual k x w * actualLowerMatrix k x w
  have hD := actualLowerMatrix_deriv_cone_bound hη hη1 w hT hc
  have hL := phaseResidualBound_nonneg k x
  have hR := pulledPhaseResidual_bound_slit (Or.inr (neg_ne_zero.mp (lower_domain_im w).ne'))
    (lower_domain_size w)
  have hW : ‖actualLowerMatrix k x w‖ ≤ 2 :=
    (actualLowerMatrix k x).norm_coe_le_norm w |>.trans (actualLowerMatrix_norm k x)
  have hS : ‖S‖ ≤ 4 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
    calc
      _ ≤ 2 * ‖pulledPhaseResidual k x w‖ * ‖actualLowerMatrix k x w‖ :=
        mat2_norm_mul_le _ _
      _ ≤ 2 * (phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) * 2 := by gcongr
      _ = _ := by ring
  have heq : (sigma3 * actualLowerMatrix k x w - actualLowerMatrix k x w * sigma3) i j =
      D i j - S i j := by
    have he := congrArg (fun M : Mat2 => M i j) (actualLowerMatrix_hasDerivAt k x w).deriv
    simp only [Matrix.add_apply] at he
    exact eq_sub_of_add_eq he.symm
  have hn : 2 * ‖actualLowerMatrix k x w i j‖ ≤
      (192 * phaseResidualBound k x / η) * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) +
        4 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
    rw [← sigma3_commutator_offdiagonal _ hij, heq]
    apply (norm_sub_le _ _).trans
    exact add_le_add
      (((norm_le_pi_norm _ _).trans (norm_le_pi_norm D _)).trans hD)
      (((norm_le_pi_norm _ _).trans (norm_le_pi_norm S _)).trans hS)
  have hs : (192 * phaseResidualBound k x / η) * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) +
      4 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) =
      2 * (offDiagonalBudget k x η * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) := by
    unfold offDiagonalBudget
    ring
  rw [hs] at hn
  linarith only [hn]


lemma lower_diagonal_source_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : LowerDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) (i : Fin 2) :
    ‖(pulledPhaseResidual k x w * actualLowerMatrix k x w) i i‖ ≤
      diagonalSourceBudget k x η * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  have hw0 : 0 < ‖(w : ℂ)‖ := zero_lt_one.trans_le hw1
  have hD := diagonalResidualBound_nonneg k x
  have hL := phaseResidualBound_nonneg k x
  have hO := offDiagonalBudget_nonneg k x hη
  have hR := pulledPhaseResidual_bound_slit (Or.inr (neg_ne_zero.mp (lower_domain_im w).ne'))
    (lower_domain_size w)
  have hW : ‖actualLowerMatrix k x w‖ ≤ 2 :=
    (actualLowerMatrix k x).norm_coe_le_norm w |>.trans (actualLowerMatrix_norm k x)
  have hp : (‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) * (‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) ≤
      ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
    rw [← Real.rpow_add hw0]
    apply Real.rpow_le_rpow_of_exponent_le hw1
    norm_num
  have hcore (a b : Fin 2) (hab : a ≠ b) :
      ‖(pulledPhaseResidual k x w * actualLowerMatrix k x w) a a‖ ≤
        diagonalSourceBudget k x η * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
    have hmul : (pulledPhaseResidual k x w * actualLowerMatrix k x w) a a =
        pulledPhaseResidual k x w a a * actualLowerMatrix k x w a a +
          pulledPhaseResidual k x w a b * actualLowerMatrix k x w b a := by
      fin_cases a <;> fin_cases b <;>
        simp_all [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have hWa : ‖actualLowerMatrix k x w a a‖ ≤ 2 :=
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans hW
    have hRab : ‖pulledPhaseResidual k x w a b‖ ≤
        phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) :=
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans hR
    rw [hmul]
    calc
      _ ≤ ‖pulledPhaseResidual k x w a a * actualLowerMatrix k x w a a‖ +
          ‖pulledPhaseResidual k x w a b * actualLowerMatrix k x w b a‖ := norm_add_le _ _
      _ ≤ (diagonalResidualBound k x * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ)) * 2 +
          (phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) *
            (offDiagonalBudget k x η * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) := by
        rw [norm_mul, norm_mul]
        apply add_le_add
        · exact mul_le_mul (lowerResidual_diagonal_bound w a) hWa
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul hRab
            (actualLowerMatrix_offdiagonal_cone_bound hη hη1 w hT hc hab.symm)
            (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg hL hO)
        dsimp [diagonalSourceBudget]
        nlinarith
  fin_cases i
  · exact hcore 0 1 (by decide)
  · exact hcore 1 0 (by decide)


theorem actualLowerMatrix_diagonal_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : LowerDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) (i : Fin 2) :
    ‖(actualLowerMatrix k x w - 1) i i‖ ≤
      diagonalTailBudget k x η * ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) := by
  have hB := diagonalSourceBudget_nonneg k x hη
  have hw0 : 0 < ‖(w : ℂ)‖ := (phaseConeThreshold_pos k x η).trans_le hT
  have hpoint {s : ℝ} (hs : 0 ≤ s) :
      ‖lowerGreenTerm k x (actualLowerMatrix k x) w s i i‖ ≤
        diagonalSourceBudget k x η * (s + (-(w : ℂ).im)) ^ (-8 / 5 : ℝ) := by
    have hsc := lowerCone_shift hη hη1 w hT hc hs
    rw [lowerGreenTerm, verticalConjugate_entry_norm]
    apply (lower_diagonal_source_cone_bound hη hη1 (lowerShift k x w s) hsc.1 hsc.2 i).trans
    rw [lowerShift_eq w hs]
    apply mul_le_mul_of_nonneg_left _ hB
    exact Real.rpow_le_rpow_of_nonpos
      (by linarith [lower_domain_im w] : 0 < s + (-(w : ℂ).im))
      (by simpa only [add_comm] using (lower_norm_lower (lower_domain_im w).le hs).2.2)
      (by norm_num)
  have hint : IntegrableOn (fun s : ℝ => diagonalSourceBudget k x η *
      (s + (-(w : ℂ).im)) ^ (-8 / 5 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-8 / 5 : ℝ)) (m := (-(w : ℂ).im))
      (by norm_num) (by linarith [lower_domain_im w])).const_mul _
  have hdiff : actualLowerMatrix k x w - 1 =
      I • lowerGreenIntegral k x (actualLowerMatrix k x) w := by
    rw [actualLowerMatrix_equation]
    change 1 + I • lowerGreenIntegral k x (actualLowerMatrix k x) w - 1 = _
    abel
  rw [hdiff, Matrix.smul_apply, norm_smul,
    Complex.norm_I, one_mul, lowerGreenIntegral,
    matrix_integral_entry (lowerGreenTerm_integrable (actualLowerMatrix k x) w)]
  calc
    _ ≤ ∫ s : ℝ in Ioi 0, diagonalSourceBudget k x η *
        (s + (-(w : ℂ).im)) ^ (-8 / 5 : ℝ) := by
      apply norm_integral_le_of_norm_le hint
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hpoint hs.le
    _ = diagonalSourceBudget k x η * ((5 / 3 : ℝ) *
        (-(w : ℂ).im) ^ (-3 / 5 : ℝ)) := by
      rw [integral_const_mul]
      congr 1
      simpa only [Complex.neg_im] using
        (vertical_eight_fifths_integral (w := -(w : ℂ)) (lower_domain_im w))
    _ ≤ diagonalSourceBudget k x η * ((5 / 3 : ℝ) *
        (η * ‖(w : ℂ)‖) ^ (-3 / 5 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5 / 3)
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hη hw0) hc (by norm_num)
    _ = _ := by rw [Real.mul_rpow hη.le (norm_nonneg _)]; dsimp [diagonalTailBudget]; ring


theorem actualLowerMatrix_precision_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : LowerDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im)) :
    ‖actualLowerMatrix k x w - 1‖ ≤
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
    exact (actualLowerMatrix_diagonal_cone_bound hη hη1 w hT hc i).trans
      (mul_le_mul_of_nonneg_right hbigD (Real.rpow_nonneg (norm_nonneg _) _))
  · have heq : (actualLowerMatrix k x w - 1) i j = actualLowerMatrix k x w i j := by
      simp [Matrix.sub_apply, hij]
    rw [heq]
    apply (actualLowerMatrix_offdiagonal_cone_bound hη hη1 w hT hc hij).trans
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num : (-6 / 5 : ℝ) ≤ -3 / 5)) hO).trans
    exact mul_le_mul_of_nonneg_right hbigO (Real.rpow_nonneg (norm_nonneg _) _)


lemma lower_printed_normalization_eq (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    branchGaugeInv (actualPhaseInverse x w) * actualLowerEntireMatrix k x (actualPhaseInverse x w) *
      phaseDiagonal (-(w : ℂ)) =
        infinityF5 k x (actualPhaseInverse x w) * actualLowerMatrix k x w := by
  rw [actualLowerEntireMatrix_matches, actualLowerPhaseMatrix, actualGF, lowerAmbient_apply]
  calc
    _ = (branchGaugeInv (actualPhaseInverse x w) * branchGauge (actualPhaseInverse x w)) *
        infinityF5 k x (actualPhaseInverse x w) * actualLowerMatrix k x w *
          (phaseDiagonal w * phaseDiagonal (-(w : ℂ))) := by noncomm_ring
    _ = _ := by
      rw [(branchGauge_inverse (slitPlane_ne_zero (lowerPhase_slit w))).1,
        (phaseDiagonal_inverse w).1, one_mul, mul_one]

lemma lower_inverse_phase_precision_conversion {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    ‖(w : ℂ)‖ ^ (-3 / 5 : ℝ) ≤
      (8 * (5 / 4 : ℝ) ^ (3 / 5 : ℝ)) / ‖branchRoot (actualPhaseInverse x w)‖ ^ 3 := by
  have hr := phaseInverse_annular_ready (lower_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (neg_ne_zero.mp (lower_domain_im w).ne')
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
theorem exists_actual_lower_printed_second_precision (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ w : LowerDomain k x,
      T ≤ ‖(w : ℂ)‖ → η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im) →
      ‖branchGaugeInv (actualPhaseInverse x w) *
      actualLowerEntireMatrix k x (actualPhaseInverse x w) *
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
  have hr := phaseInverse_annular_ready (lower_domain_size w)
  have ht := (infinityTail_large hr.2.1).1
  have hnormF := (infinityF5_tail_precision hr.2.1).2.2
  have hW := actualLowerMatrix_precision_cone_bound hη hη1 w hT hc
  have hRem := infinityF5_printed_remainder_bound (k := k) (x := x) ht
  have hconv := lower_inverse_phase_precision_conversion w
  rw [lower_printed_normalization_eq]
  have heq : infinityF5 k x (actualPhaseInverse x w) * actualLowerMatrix k x w -
      printedSecondPolynomial k x (actualPhaseInverse x w) =
      infinityF5 k x (actualPhaseInverse x w) * (actualLowerMatrix k x w - 1) +
        (infinityF5 k x (actualPhaseInverse x w) -
          printedSecondPolynomial k x (actualPhaseInverse x w)) := by noncomm_ring
  rw [heq]
  calc
    _ ≤ ‖infinityF5 k x (actualPhaseInverse x w) * (actualLowerMatrix k x w - 1)‖ +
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


theorem exists_actual_lower_printed_first_precision (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ w : LowerDomain k x,
      T ≤ ‖(w : ℂ)‖ → η * ‖(w : ℂ)‖ ≤ (-(w : ℂ).im) →
      ‖branchGaugeInv (actualPhaseInverse x w) *
      actualLowerEntireMatrix k x (actualPhaseInverse x w) *
        phaseDiagonal (-(w : ℂ)) -
          (1 - (branchRoot (actualPhaseInverse x w))⁻¹ • (actualKapaevH k x • sigma3))‖ ≤
            C * ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) := by
  obtain ⟨C, T, hC, hT, hsecond⟩ := exists_actual_lower_printed_second_precision k hx η hη hη1
  let B : Mat2 := ((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
    (actualKapaevY k x / 2) • sigma1
  refine ⟨C + ‖B‖, T, by linarith [norm_nonneg B], hT, ?_⟩
  intro w hw hc
  have hsec := hsecond w hw hc
  have ht := (infinityTail_large
    (phaseInverse_annular_ready (lower_domain_size w)).2.1).1
  have hnorm : 1 ≤ ‖actualPhaseInverse x w‖ := by
    have hh := branchRoot_norm_sq (actualPhaseInverse x w)
    nlinarith
  have hp : ‖actualPhaseInverse x w‖ ^ (-3 / 2 : ℝ) ≤
      ‖actualPhaseInverse x w‖ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnorm (by norm_num)
  have heq : branchGaugeInv (actualPhaseInverse x w) *
      actualLowerEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) -
        (1 - (branchRoot (actualPhaseInverse x w))⁻¹ • (actualKapaevH k x • sigma3)) =
      (branchGaugeInv (actualPhaseInverse x w) *
        actualLowerEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) -
          printedSecondPolynomial k x (actualPhaseInverse x w)) +
        (actualPhaseInverse x w)⁻¹ • B := by
    dsimp [printedSecondPolynomial, B]
    abel
  rw [heq]
  calc
    _ ≤ ‖branchGaugeInv (actualPhaseInverse x w) *
        actualLowerEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) -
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

end WP.Analysis.PainleveLowerActual
