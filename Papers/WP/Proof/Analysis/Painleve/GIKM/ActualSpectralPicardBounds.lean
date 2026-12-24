import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralPicardPolynomial

/-! Honest factor-two elementwise matrix estimates and actual Picard factorial bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralActual
open Complex Set Filter Metric MeasureTheory Matrix
open PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- This norm is the sup of entries: a TWO-dimensional matrix product costs a factor TWO. -/
lemma mat2_norm_mul_le (U V : Mat2) : ‖U * V‖ ≤ 2 * ‖U‖ * ‖V‖ := by
  have hu (i j : Fin 2) : ‖U i j‖ ≤ ‖U‖ :=
    (norm_le_pi_norm (U i) j).trans (norm_le_pi_norm U i)
  have hv (i j : Fin 2) : ‖V i j‖ ≤ ‖V‖ :=
    (norm_le_pi_norm (V i) j).trans (norm_le_pi_norm V i)
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  change ‖∑ l : Fin 2, U i l * V l j‖ ≤ _
  rw [Fin.sum_univ_two]
  calc
    _ ≤ ‖U i 0 * V 0 j‖ + ‖U i 1 * V 1 j‖ := norm_add_le _ _
    _ = ‖U i 0‖ * ‖V 0 j‖ + ‖U i 1‖ * ‖V 1 j‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖U‖ * ‖V‖ + ‖U‖ * ‖V‖ := add_le_add
      (mul_le_mul (hu _ _) (hv _ _) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (hu _ _) (hv _ _) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The actual coefficients, not a new polynomial supplied by a caller. -/
def spectralCoefficient (k : ℤ) (x : ℂ) : Fin 3 → Mat2 :=
  ![!![-deriv (actualKapaevY k) x, x + 2 * (actualKapaevY k x) ^ 2;
        -2 * actualKapaevY k x, deriv (actualKapaevY k) x],
    !![0, 2 * actualKapaevY k x; 2, 0], !![0, 2; 0, 0]]

def spectralBudget (k : ℤ) (x : ℂ) (R : ℝ) : ℝ :=
  2 * (‖spectralCoefficient k x 0‖ + R * ‖spectralCoefficient k x 1‖ +
    R ^ 2 * ‖spectralCoefficient k x 2‖)

lemma spectralBudget_nonneg (k : ℤ) (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ spectralBudget k x R := by
  dsimp [spectralBudget]
  positivity

lemma actualLaxA_polynomial (k : ℤ) (x lam : ℂ) :
    actualLaxA k lam x = spectralCoefficient k x 0 +
      lam • spectralCoefficient k x 1 + lam ^ 2 • spectralCoefficient k x 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualLaxA, spectralCoefficient] <;> ring

lemma actualLaxA_disc_norm (k : ℤ) (x : ℂ) {R : ℝ} (_hR : 0 ≤ R)
    {lam : ℂ} (hLam : ‖lam‖ ≤ R) : ‖actualLaxA k lam x‖ ≤ spectralBudget k x R / 2 := by
  rw [actualLaxA_polynomial]
  calc
    _ ≤ ‖spectralCoefficient k x 0‖ + ‖lam • spectralCoefficient k x 1‖ +
        ‖lam ^ 2 • spectralCoefficient k x 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖spectralCoefficient k x 0‖ + ‖lam‖ * ‖spectralCoefficient k x 1‖ +
        ‖lam‖ ^ 2 * ‖spectralCoefficient k x 2‖ := by rw [norm_smul, norm_smul, norm_pow]
    _ ≤ ‖spectralCoefficient k x 0‖ + R * ‖spectralCoefficient k x 1‖ +
        R ^ 2 * ‖spectralCoefficient k x 2‖ := by gcongr
    _ = _ := by dsimp [spectralBudget]; ring

lemma actualLaxA_continuous_spectral (k : ℤ) (x : ℂ) :
    Continuous (fun lam : ℂ => actualLaxA k lam x) := by
  change Continuous (fun lam : ℂ => !![-deriv (actualKapaevY k) x,
    2 * lam ^ 2 + 2 * actualKapaevY k x * lam + x + 2 * (actualKapaevY k x) ^ 2;
    2 * (lam - actualKapaevY k x), deriv (actualKapaevY k) x])
  fun_prop

/-- The radial identity is derived from the PROVED polynomial derivative at every point. -/
lemma picardTerm_radial_integral (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) :
    picardTerm k x (n + 1) lam =
      lam • ∫ t : ℝ in 0..1, actualLaxA k ((t : ℂ) * lam) x *
        picardTerm k x n ((t : ℂ) * lam) := by
  have hc : Continuous (fun t : ℝ => actualLaxA k ((t : ℂ) * lam) x *
      picardTerm k x n ((t : ℂ) * lam)) :=
    ((actualLaxA_continuous_spectral k x).comp (by fun_prop)).mul
      ((picardTerm_differentiable k x n).continuous.comp (by fun_prop))
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => picardTerm k x (n + 1) ((t : ℂ) * lam))
      (lam • (actualLaxA k ((t : ℂ) * lam) x * picardTerm k x n ((t : ℂ) * lam))) t := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * lam) lam t := by
      simpa only [one_mul, Complex.ofReal_one, id_eq] using
        ((hasDerivAt_id t).ofReal_comp.mul_const lam)
    exact (picardTerm_succ_hasDerivAt k x n _).scomp t ht
  have hi : IntervalIntegrable (fun t : ℝ => lam •
      (actualLaxA k ((t : ℂ) * lam) x * picardTerm k x n ((t : ℂ) * lam))) volume 0 1 :=
    ((continuous_const : Continuous (fun _ : ℝ => lam)).smul hc).intervalIntegrable 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [intervalIntegral.integral_smul] at he
  simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    picardTerm_succ_at_zero, sub_zero] using he.symm

/-- A single polynomial sequence has a genuine uniform factorial bound on EVERY disc. -/
theorem picardTerm_factorial_bound (k : ℤ) (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ (n : ℕ) (lam : ℂ), ‖lam‖ ≤ R →
      ‖picardTerm k x n lam‖ ≤ spectralBudget k x R ^ n * ‖lam‖ ^ n / (n.factorial : ℝ) := by
  have hM := spectralBudget_nonneg k x hR
  intro n
  induction n with
  | zero => intro lam _; simp [picardTerm_zero]
  | succ n ih =>
    intro lam hLam
    rw [picardTerm_radial_integral, norm_smul]
    have hInt : ‖∫ t : ℝ in 0..1, actualLaxA k ((t : ℂ) * lam) x *
        picardTerm k x n ((t : ℂ) * lam)‖ ≤
        ∫ t : ℝ in 0..1,
          spectralBudget k x R ^ (n + 1) * ‖lam‖ ^ n / (n.factorial : ℝ) * t ^ n := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · apply Filter.Eventually.of_forall
        intro t ht
        have ht0 : 0 ≤ t := ht.1.le
        have htz : ‖(t : ℂ) * lam‖ = t * ‖lam‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        have htR : ‖(t : ℂ) * lam‖ ≤ R := by
          rw [htz]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg lam)).trans (by simpa using hLam)
        have hA := actualLaxA_disc_norm k x hR htR
        have hP := ih _ htR
        calc
          _ ≤ 2 * ‖actualLaxA k ((t : ℂ) * lam) x‖ *
              ‖picardTerm k x n ((t : ℂ) * lam)‖ := mat2_norm_mul_le _ _
          _ ≤ 2 * (spectralBudget k x R / 2) *
              (spectralBudget k x R ^ n * ‖(t : ℂ) * lam‖ ^ n / (n.factorial : ℝ)) := by
            gcongr
          _ = _ := by rw [htz, mul_pow, pow_succ]; ring
      · exact (by fun_prop : Continuous (fun t : ℝ =>
          spectralBudget k x R ^ (n + 1) * ‖lam‖ ^ n /
            (n.factorial : ℝ) * t ^ n)).intervalIntegrable
            0 1
    apply (mul_le_mul_of_nonneg_left hInt (norm_nonneg lam)).trans_eq
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
    ring

end WP.Analysis.PainleveSpectralActual
