import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeStein

/-! A quantitative characteristic-function equation from exchanging two
letters of an odd bridge. The scales are those of the given coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
local notation "N" => ((2 * m + 1 : ℕ) : ℝ)
local notation "M" => (Fintype.card (OddBridge m) : ℝ)

def phase (t x : ℝ) : ℂ := Complex.exp (↑(t * x) * Complex.I)

def phaseSlope (t x : ℝ) : ℂ := t * Complex.I * phase t x

theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_phaseSlope (t x : ℝ) : ‖phaseSlope t x‖ = |t| := by
  simp [phaseSlope, norm_phase]

private theorem phase_error {t x y : ℝ} (ht : |t| ≤ 1) (h : |y - x| ≤ 1) :
    ‖phase t y - phase t x - (y - x) • phaseSlope t x‖ ≤ |y - x| ^ 2 := by
  let z : ℂ := ↑(t * (y - x)) * Complex.I
  have hz : ‖z‖ ≤ |y - x| := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have he : phase t y = Complex.exp z * phase t x := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    unfold z
    push_cast
    ring
  have hb : phase t y - phase t x - (y - x) • phaseSlope t x =
      (Complex.exp z - 1 - z) * phase t x := by
    rw [he, Complex.real_smul, phaseSlope]
    unfold z
    push_cast
    ring
  rw [hb, norm_mul, norm_phase, mul_one]
  exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans h)).trans (pow_le_pow_left₀
    (norm_nonneg _) hz _)

private theorem projection_deviation (a : Slot → ℝ) {b : ℝ} (hb : ∀ i, |a i| ≤ b)
    (w : OddBridge m) (i j : Slot) :
    |projection a (transpose i j w) - projection a w| ≤ 4 * b := by
  rw [projection_transpose, abs_mul]
  have hu := (abs_sub _ _).trans (add_le_add (hb i) (hb j))
  have hv := abs_sub (w.step j) (w.step i)
  rw [step_abs, step_abs] at hv
  exact (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans (by linarith)

private def rowError (a : Slot → ℝ) (w : OddBridge m) (t : ℝ) : ℂ :=
  ∑ i, ∑ j, (a i * w.step j) • (phase t (projection a (transpose i j w)) -
    phase t (projection a w) - (projection a (transpose i j w) - projection a w) •
      phaseSlope t (projection a w))

private theorem row_bound (a : Slot → ℝ) {b t : ℝ} (hb : ∀ i, |a i| ≤ b)
    (hb₁ : 4 * b ≤ 1) (ht : |t| ≤ 1) (w : OddBridge m) :
    ‖rowError a w t‖ ≤ N * (N * (16 * b ^ 3)) := by
  have hp := (abs_nonneg _).trans (hb 0)
  have h (i j : Slot) :
      ‖(a i * w.step j) • (phase t (projection a (transpose i j w)) -
          phase t (projection a w) - (projection a (transpose i j w) - projection a w) •
            phaseSlope t (projection a w))‖ ≤ 16 * b ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, step_abs, mul_one]
    have he := projection_deviation a hb w i j
    apply (mul_le_mul (hb i) ((phase_error ht (he.trans hb₁)).trans
      (pow_le_pow_left₀ (abs_nonneg _) he 2)) (norm_nonneg _) hp).trans
    exact le_of_eq (by ring)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun j _ => h i j)))).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

private theorem row_eq (a : Slot → ℝ) (ha : ∑ i, a i = 0) (w : OddBridge m) (t : ℝ) :
    rowError a w t =
      (∑ i, ∑ j, (a i * w.step j) •
        (phase t (projection a (transpose i j w)) - phase t (projection a w))) -
      (N * energy a + remainder a w) • phaseSlope t (projection a w) := by
  rw [← projection_quadratic a ha]
  simp only [rowError, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]

/-- All dimensions are allowed, with no independence assumption on the steps. -/
theorem projection_phase_error (hm : 0 < m) (a : Slot → ℝ) (ha : ∑ i, a i = 0)
    {b t : ℝ} (hb : ∀ i, |a i| ≤ b) (hb₁ : 4 * b ≤ 1) (ht : |t| ≤ 1) :
    ‖(∑ w : OddBridge m, projection a w • phase t (projection a w)) -
      energy a • ∑ w : OddBridge m, phaseSlope t (projection a w)‖ ≤
        M * (16 * N * b ^ 3 + 3 * energy a / N) := by
  have h₁ : ‖∑ w : OddBridge m, rowError a w t‖ ≤ M * (N * (N * (16 * b ^ 3))) := by
    apply ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun w _ => row_bound a hb hb₁ ht w))).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h₂ : ‖∑ w : OddBridge m, remainder a w • phaseSlope t (projection a w)‖ ≤
      3 * M * energy a := by
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum ?_) (remainder_total hm a ha)
    intro w _
    rw [norm_smul, Real.norm_eq_abs, norm_phaseSlope]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have h := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  simp_rw [row_eq a ha, add_smul] at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, projection_stein a ha,
    ← Finset.smul_sum, sub_add_eq_sub_sub, sub_add_cancel, mul_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ N)] at h
  apply le_of_mul_le_mul_left _ (show 0 < N by positivity)
  refine h.trans (le_of_eq ?_)
  have hn : N ≠ 0 := by positivity
  field_simp

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
