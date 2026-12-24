import Papers.WP.Proof.Spectral.Chebyshev.FourierCoefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! Derivative bounds for the actual Chebyshev polynomial summands on the closed interval. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.Chebyshev.Classical

open Set Polynomial
open scoped Polynomial

private theorem iteratedDeriv_evalPolynomial (k : ℕ) (p : ℝ[X]) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply']
    exact (Polynomial.derivative^[k] p).deriv

private theorem derivative_T_at_one_le (j k : ℕ) :
    (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (j : ℤ))).eval 1 ≤
      (j : ℝ) ^ (2 * k) := by
  let A (k : ℕ) : ℝ :=
    (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (j : ℤ))).eval 1
  change A k ≤ (j : ℝ) ^ (2 * k)
  have hA (k : ℕ) : 0 ≤ A k :=
    (abs_nonneg _).trans (Polynomial.Chebyshev.abs_iterate_derivative_T_real_le
      (j : ℤ) k (x := 1) (by norm_num))
  induction k with
  | zero => simp [A, Polynomial.Chebyshev.T_eval_one]
  | succ k ih =>
    have hRec : (2 * (k : ℝ) + 1) * A (k + 1) = ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) * A k := by
      simpa only [A, Int.cast_natCast] using
        Polynomial.Chebyshev.iterate_derivative_T_eval_one_recurrence (R := ℝ) (j : ℤ) k
    calc
      A (k + 1) ≤ (2 * (k : ℝ) + 1) * A (k + 1) :=
        le_mul_of_one_le_left (hA (k + 1)) (by
          have hk : (0 : ℝ) ≤ k := by positivity
          linarith only [hk])
      _ = ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) * A k := hRec
      _ ≤ (j : ℝ) ^ 2 * A k :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (hA k)
      _ ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (j : ℝ) ^ (2 * (k + 1)) := by rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]

/-- Physical derivatives of the literal shifted basis on the entire closed
interval, including its endpoints. -/
theorem shifted_basis_derivative_le (a : ℝ) (ha : 0 < a) (j k : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    |iteratedDeriv k
      (fun y => ((Polynomial.Chebyshev.T ℝ (j : ℤ)).comp
        (Polynomial.C (2 / a) * Polynomial.X - Polynomial.C 1)).eval y) x| ≤
      (2 / a) ^ k * (j : ℝ) ^ (2 * k) := by
  let p := Polynomial.Chebyshev.T ℝ (j : ℤ)
  have hF : (fun y : ℝ => (p.comp (Polynomial.C (2 / a) * Polynomial.X - Polynomial.C 1)).eval y)
      = fun y => p.eval ((2 / a) * y - 1) := by
    funext y
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hp : ContDiff ℝ k (fun y : ℝ => p.eval y) := by
    simpa using p.contDiff_aeval (𝕜 := ℝ) k
  have hg : ContDiff ℝ k (fun y : ℝ => p.eval (y - 1)) :=
    hp.comp (contDiff_id.sub contDiff_const)
  change |iteratedDeriv k
    (fun y => (p.comp (Polynomial.C (2 / a) * Polynomial.X - Polynomial.C 1)).eval y) x| ≤ _
  rw [hF]
  have hScale := iteratedDeriv_comp_const_mul hg (2 / a)
  have hTranslate := iteratedDeriv_comp_sub_const k (fun y : ℝ => p.eval y) (1 : ℝ)
  have hA : 0 ≤ 2 / a := div_nonneg (by norm_num) ha.le
  have hLower : -1 ≤ (2 / a) * x - 1 := by nlinarith only [mul_nonneg hA hx.1]
  have hUpper : (2 / a) * x - 1 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx.2 hA
    rw [div_mul_cancel₀ _ ha.ne'] at h
    linarith
  rw [hScale]
  change |(2 / a) ^ k * iteratedDeriv k (fun y => p.eval (y - 1)) ((2 / a) * x)| ≤ _
  rw [hTranslate, iteratedDeriv_evalPolynomial, abs_mul, abs_of_nonneg (pow_nonneg hA _)]
  exact mul_le_mul_of_nonneg_left
    ((Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (j : ℤ) k
      (abs_le.mpr ⟨hLower, hUpper⟩)).trans (derivative_T_at_one_le j k))
    (pow_nonneg hA _)

end WP.V5.Spectral.Chebyshev.Classical

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.Chebyshev.Classical

open Set Polynomial
open WP.V5.Task2.CriticalMoving
open scoped Polynomial

/-- The exact polynomial summand of the original degree-truncated series. -/
def shiftedChebyshevTerm (a : ℝ) (ξ : ℝ → ℝ) (j : ℕ) : Polynomial ℝ :=
  Polynomial.C (shiftedChebyshevCoefficient a ξ j) *
    (Polynomial.Chebyshev.T ℝ (j : ℤ)).comp
      (Polynomial.C (2 / a) * Polynomial.X - Polynomial.C 1)

theorem shiftedChebyshevTerm_smooth (a : ℝ) (ξ : ℝ → ℝ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (shiftedChebyshevTerm a ξ j).eval x) := by
  simpa using (shiftedChebyshevTerm a ξ j).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)

/-- The finite constant in the uniform derivative majorant of the tail. -/
def shiftedChebyshevBound (a : ℝ) (K m : ℕ) : ℝ :=
  let R := K + 2 * m + 2
  2 * ((R.factorial : ℝ) * max 1 (a / 2) ^ R) * max 1 (2 / a) ^ m

theorem shiftedChebyshevBound_pos (a : ℝ) (K m : ℕ) :
    0 < shiftedChebyshevBound a K m := by
  let R := K + 2 * m + 2
  have hR : (0 : ℝ) < R.factorial := by exact_mod_cast Nat.factorial_pos R
  have hA : 0 < max 1 (a / 2) := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < max 1 (2 / a) := zero_lt_one.trans_le (le_max_left _ _)
  change 0 < 2 * ((R.factorial : ℝ) * max 1 (a / 2) ^ R) * max 1 (2 / a) ^ m
  positivity

/-- Uniform summand estimate for each original derivative order, including
both interval endpoints and the frequency one. -/
theorem shiftedChebyshevTerm_derivative_le (a : ℝ) (ha : 0 < a) (K m : ℕ)
    (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    {k j : ℕ} (hk : k ≤ m) (hj : 0 < j) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖iteratedDeriv k (fun x : ℝ => (shiftedChebyshevTerm a ξ j).eval x) x‖ ≤
      (shiftedChebyshevBound a K m * compactDerivativeNorm a (K + 2 * m + 2) ξ) /
        (j : ℝ) ^ (K + 2) := by
  let R := K + 2 * m + 2
  let M := compactDerivativeNorm a R ξ
  let c := shiftedChebyshevCoefficient a ξ j
  let t := (Polynomial.Chebyshev.T ℝ (j : ℤ)).comp
      (Polynomial.C (2 / a) * Polynomial.X - Polynomial.C 1)
  rw [Real.norm_eq_abs]
  change |iteratedDeriv k (fun x : ℝ => (Polynomial.C c * t).eval x) x| ≤ _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, iteratedDeriv_const_mul_field, abs_mul]
  have hScale : 0 ≤ 2 / a := div_nonneg (by norm_num) ha.le
  have hPower : 0 ≤ (2 / a) ^ k := pow_nonneg hScale k
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hjOne : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hDegrees : (j : ℝ) ^ (2 * k) * (j : ℝ) ^ (K + 2) ≤ (j : ℝ) ^ R := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hjOne (by dsimp only [R]; omega)
  have hMon : (2 / a) ^ k ≤ max 1 (2 / a) ^ m := by
    exact (pow_le_pow_left₀ hScale (le_max_right _ _) k).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  let cBound := 2 * ((R.factorial : ℝ) * M * max 1 (a / 2) ^ R)
  have hCoeff : (j : ℝ) ^ R * |c| ≤ cBound := shiftedChebyshevCoefficient_decay a ha R ξ hξ j hj
  have hcNonneg : 0 ≤ cBound := (mul_nonneg (pow_nonneg hjR.le R) (abs_nonneg _)).trans hCoeff
  apply (le_div_iff₀ (pow_pos hjR _)).2
  calc
    |c| * |iteratedDeriv k (fun x : ℝ => t.eval x) x| * (j : ℝ) ^ (K + 2)
        ≤ |c| * ((2 / a) ^ k * (j : ℝ) ^ (2 * k)) * (j : ℝ) ^ (K + 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shifted_basis_derivative_le a ha j k hx) (abs_nonneg _))
        (pow_nonneg hjR.le _)
    _ = (|c| * (2 / a) ^ k) * ((j : ℝ) ^ (2 * k) * (j : ℝ) ^ (K + 2)) := by ring
    _ ≤ (|c| * (2 / a) ^ k) * (j : ℝ) ^ R :=
      mul_le_mul_of_nonneg_left hDegrees (mul_nonneg (abs_nonneg _) hPower)
    _ = ((j : ℝ) ^ R * |c|) * (2 / a) ^ k := by ring
    _ ≤ cBound * max 1 (2 / a) ^ m := mul_le_mul hCoeff hMon hPower hcNonneg
    _ = shiftedChebyshevBound a K m * compactDerivativeNorm a R ξ := by
      dsimp [shiftedChebyshevBound, cBound, M, R]
      ring

end WP.V5.Spectral.Chebyshev.Classical
