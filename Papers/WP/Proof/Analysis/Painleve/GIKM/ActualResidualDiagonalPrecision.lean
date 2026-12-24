import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalMatrixNormalization

/-! Exact entry cancellations and actual residual precision, without whole-norm shortcuts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma infinityE_initial_diagonal_zero (k : ℤ) (x : ℂ) (i : Fin 2) :
    infinityECoefficient k x 0 i i = 0 ∧ infinityECoefficient k x 1 i i = 0 := by
  fin_cases i <;> constructor <;>
    simp [infinityECoefficient, infinityFCoefficient, actualKapaevH,
      sigma1, sigma3, sigmaJ] <;> ring

lemma finite_laurent_entry_bound (a : Fin 5 → Mat2) {t : ℂ} {i j : Fin 2} {n p : ℕ}
    (ht : 1 ≤ ‖t‖) (hz : ∀ r : Fin 5, r.val + n < p → a r i j = 0) :
    ‖(∑ r : Fin 5, (t ^ (r.val + n))⁻¹ • a r) i j‖ ≤
      (∑ r : Fin 5, ‖a r‖) / ‖t‖ ^ p := by
  rw [Matrix.sum_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r : Fin 5, ‖a r‖ / ‖t‖ ^ p := by
      apply Finset.sum_le_sum
      intro r _
      by_cases hp : p ≤ r.val + n
      · have he : ‖a r i j‖ ≤ ‖a r‖ :=
          (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
        simp only [Matrix.smul_apply, norm_smul, norm_inv, norm_pow]
        calc
          _ = ‖a r i j‖ / ‖t‖ ^ (r.val + n) := by ring
          _ ≤ ‖a r‖ / ‖t‖ ^ (r.val + n) :=
            div_le_div_of_nonneg_right he (pow_nonneg (norm_nonneg _) _)
          _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _)
            (pow_pos (zero_lt_one.trans_le ht) _) (pow_le_pow_right₀ ht hp)
      · rw [Matrix.smul_apply, hz r (by omega), smul_zero, norm_zero]
        positivity
    _ = _ := by rw [← Finset.sum_div]

lemma infinityF5_offdiagonal_bound {k : ℤ} {x lam : ℂ} {i j : Fin 2}
    (ht : 1 ≤ ‖branchRoot lam‖) (hij : i ≠ j) :
    ‖infinityF5 k x lam i j‖ ≤ infinityFBound k x / ‖branchRoot lam‖ ^ 2 := by
  simp only [infinityF5, Matrix.add_apply, Matrix.one_apply, hij, ite_false, zero_add]
  apply finite_laurent_entry_bound _ ht
  intro r hr
  have hzero : r = 0 := Fin.ext (by omega)
  subst r
  fin_cases i <;> fin_cases j <;> simp_all [infinityFCoefficient, sigma3]

lemma infinityE5_diagonal_bound {k : ℤ} {x lam : ℂ} (hlam : lam ≠ 0)
    (ht : 1 ≤ ‖branchRoot lam‖) (i : Fin 2) :
    ‖infinityE5 k x lam i i‖ ≤ infinityEBound k x / ‖branchRoot lam‖ ^ 5 := by
  rw [infinityE5_exact_laurent k x hlam]
  apply finite_laurent_entry_bound _ ht
  intro r hr
  fin_cases r
  · exact (infinityE_initial_diagonal_zero k x i).1
  · exact (infinityE_initial_diagonal_zero k x i).2
  all_goals norm_num at hr

lemma infinityF5_tail_precision {k : ℤ} {x lam : ℂ}
    (hlam : infinityTailRadius k x ≤ ‖lam‖) :
    ‖infinityF5 k x lam - 1‖ ≤ 1 / 8 ∧
      ‖Matrix.det (infinityF5 k x lam)‖⁻¹ ≤ 2 ∧ ‖infinityF5 k x lam‖ ≤ 3 / 2 := by
  obtain ⟨ht, hlarge⟩ := infinityTail_large hlam
  have hr : 0 < ‖branchRoot lam‖ := zero_lt_one.trans_le ht
  have hsmall : ‖infinityF5 k x lam - 1‖ ≤ 1 / 8 := by
    apply (infinityF5_sub_one_bound ht).trans
    apply (div_le_iff₀ hr).mpr
    linarith
  have hd := mat2_det_close_one hsmall
  have hdet : 1 / 2 ≤ ‖Matrix.det (infinityF5 k x lam)‖ := by
    have he := norm_sub_norm_le (1 : ℂ) (Matrix.det (infinityF5 k x lam))
    rw [norm_one, norm_sub_rev] at he
    linarith
  refine ⟨hsmall, ?_, ?_⟩
  · apply (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hdet)).mpr
    linarith
  · have he : infinityF5 k x lam = (infinityF5 k x lam - 1) + 1 := by abel
    calc
      _ = ‖(infinityF5 k x lam - 1) + 1‖ := congrArg norm he
      _ ≤ ‖infinityF5 k x lam - 1‖ + ‖(1 : Mat2)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith

lemma infinityF5Inv_offdiagonal_bound {k : ℤ} {x lam : ℂ} {i j : Fin 2}
    (hlam : infinityTailRadius k x ≤ ‖lam‖) (hij : i ≠ j) :
    ‖infinityF5Inv k x lam i j‖ ≤
      2 * infinityFBound k x / ‖branchRoot lam‖ ^ 2 := by
  have ht := (infinityTail_large hlam).1
  have hd := (infinityF5_tail_precision hlam).2.1
  have he := infinityF5_offdiagonal_bound (k := k) (x := x) ht hij
  have ha : ‖Matrix.adjugate (infinityF5 k x lam) i j‖ = ‖infinityF5 k x lam i j‖ := by
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.adjugate_fin_two]
  simp only [infinityF5Inv, Matrix.smul_apply, norm_smul, norm_inv, ha]
  calc
    _ ≤ 2 * (infinityFBound k x / ‖branchRoot lam‖ ^ 2) :=
      mul_le_mul hd he (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma infinityR5_diagonal_bound {k : ℤ} {x lam : ℂ} (hlam : lam ≠ 0)
    (hsize : infinityTailRadius k x ≤ ‖lam‖) (i : Fin 2) :
    ‖infinityR5 k x lam i i‖ ≤
      ((3 + 2 * infinityFBound k x) * infinityEBound k x) / ‖branchRoot lam‖ ^ 5 := by
  have ht := (infinityTail_large hsize).1
  have ht0 : 0 < ‖branchRoot lam‖ := zero_lt_one.trans_le ht
  have hF := infinityFBound_nonneg k x
  have hE := infinityEBound_nonneg k x
  have hi := (infinityF5_inverse_tail hsize).2.2
  have he := infinityE5_tail_bound (k := k) (x := x) hlam ht
  have hdiag (a : Fin 2) := infinityE5_diagonal_bound (k := k) (x := x) hlam ht a
  have hcore (a b : Fin 2) (hab : a ≠ b) :
      ‖infinityR5 k x lam a a‖ ≤
        ((3 + 2 * infinityFBound k x) * infinityEBound k x) / ‖branchRoot lam‖ ^ 5 := by
    have hmul : infinityR5 k x lam a a =
        infinityF5Inv k x lam a a * infinityE5 k x lam a a +
          infinityF5Inv k x lam a b * infinityE5 k x lam b a := by
      fin_cases a <;> fin_cases b <;>
        simp_all [infinityR5, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have hia : ‖infinityF5Inv k x lam a a‖ ≤ 3 :=
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans hi
    have hea : ‖infinityE5 k x lam b a‖ ≤ infinityEBound k x / ‖branchRoot lam‖ ^ 3 :=
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans he
    rw [hmul]
    calc
      _ ≤ ‖infinityF5Inv k x lam a a * infinityE5 k x lam a a‖ +
          ‖infinityF5Inv k x lam a b * infinityE5 k x lam b a‖ := norm_add_le _ _
      _ ≤ 3 * (infinityEBound k x / ‖branchRoot lam‖ ^ 5) +
          (2 * infinityFBound k x / ‖branchRoot lam‖ ^ 2) *
            (infinityEBound k x / ‖branchRoot lam‖ ^ 3) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hia (hdiag a) (norm_nonneg _) (by norm_num))
          (mul_le_mul (infinityF5Inv_offdiagonal_bound hsize hab) hea
            (norm_nonneg _) (by positivity))
      _ = _ := by field_simp
  fin_cases i
  · exact hcore 0 1 (by decide)
  · exact hcore 1 0 (by decide)

def diagonalResidualBound (k : ℤ) (x : ℂ) : ℝ :=
  256 * (3 + 2 * infinityFBound k x) * infinityEBound k x

lemma diagonalResidualBound_nonneg (k : ℤ) (x : ℂ) : 0 ≤ diagonalResidualBound k x := by
  have hF := infinityFBound_nonneg k x
  have hE := infinityEBound_nonneg k x
  unfold diagonalResidualBound
  positivity

/-- Actual diagonal residual has exponent -8/5, proved from the true entry cancellations. -/
theorem pulledPhaseResidual_diagonal_bound {k : ℤ} {x : ℂ} (w : VerticalDomain k x)
    (i : Fin 2) : ‖pulledPhaseResidual k x w i i‖ ≤
      diagonalResidualBound k x * ‖(w : ℂ)‖ ^ (-8 / 5 : ℝ) := by
  have hr := phaseInverse_annular_ready (vertical_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (vertical_domain_im w).ne'
  have ht : 0 < ‖phaseRoot x w‖ := zero_lt_one.trans hr.2.2.1
  have hu : 0 < ‖phaseScale (w : ℂ)‖ :=
    norm_pos_iff.mpr (phaseScale_ne_zero (slitPlane_ne_zero hs))
  have hlow := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  have hInv : ‖deriv (actualPhaseInverse x) w‖ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ := by
    rw [(actualPhaseInverse_hasDerivAt_slit hs hr.1).deriv, norm_inv]
    exact inv_anti₀ (pow_pos ht 3) hlow
  have hR := infinityR5_diagonal_bound (slitPlane_ne_zero (verticalPhase_slit w)) hr.2.1 i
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

end WP.Analysis.PainleveVerticalActual
