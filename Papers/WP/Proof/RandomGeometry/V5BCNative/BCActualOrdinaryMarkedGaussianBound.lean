import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCUnitCharacterDeficit
import Papers.WP.Proof.Analysis.PositiveSeriesCharacteristic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Local Gaussian damping on both frequency axes, from the actual
positive atoms of the joint offspring and red-leaf mark. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem norm_exp_I_sub_exp_I_sq (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖^2 =
      2 * (1 - Real.cos (a - b)) := by
  have hNorm (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hConj : (starRingEnd ℂ) (Complex.exp ((b : ℂ) * Complex.I)) =
      Complex.exp (-((b : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hCross : Complex.exp ((a : ℂ) * Complex.I) *
      Complex.exp (-((b : ℂ) * Complex.I)) = Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm (Complex.exp ((a : ℂ) * Complex.I)),
    ← Complex.sq_norm (Complex.exp ((b : ℂ) * Complex.I)), hNorm, hNorm, hConj, hCross]
  have hRe (x : ℝ) : (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [hRe]
  ring

private theorem actualMarkedPhase_eq_exp (m : ℕ × ℕ) (t u : ℝ) :
    integerPairBridgePhase (actualBCMarkedOffspringStep m) (t, u) =
      Complex.exp (((((m.1 : ℝ) - 1) * t + (m.2 : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
  unfold integerPairBridgePhase integerBridgePhase actualBCMarkedOffspringStep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Uniform Gaussian damping of the actual joint characteristic function
on a neighborhood of its unique unit frequency. -/
theorem actualBCMarkedOffspring_characteristic_gaussian_damping :
    ∃ c : ℝ, 0 < c ∧ ∀ t u : ℝ, |t| ≤ Real.pi / 2 → |u| ≤ Real.pi / 2 →
      ‖actualBCMarkedOffspringCharacteristic (t, u)‖ ≤
        Real.exp (-c * ‖(t, u)‖^2) := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let e : ℝ := min (ordinaryMarkedOffspringWeight (0, 1)).toReal
    (min (ordinaryMarkedOffspringWeight (1, 1)).toReal
      (ordinaryMarkedOffspringWeight (2, 0)).toReal)
  have h₀ : 0 < (ordinaryMarkedOffspringWeight (0, 1)).toReal :=
    ENNReal.toReal_pos ordinaryMarkedOffspringWeight_zero_one_pos.ne'
      (ordinaryMarkedOffspringWeight_ne_top 0 1)
  have h₁ : 0 < (ordinaryMarkedOffspringWeight (1, 1)).toReal :=
    ENNReal.toReal_pos ordinaryMarkedOffspringWeight_one_one_pos.ne'
      (ordinaryMarkedOffspringWeight_ne_top 1 1)
  have h₂ : 0 < (ordinaryMarkedOffspringWeight (2, 0)).toReal :=
    ENNReal.toReal_pos ordinaryMarkedOffspringWeight_two_zero_pos.ne'
      (ordinaryMarkedOffspringWeight_ne_top 2 0)
  have he : 0 < e := lt_min h₀ (lt_min h₁ h₂)
  let scale := e * (2 / Real.pi^2)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  refine ⟨scale / 24, by positivity, ?_⟩
  intro t u ht hu
  let z (m : ℕ × ℕ) := integerPairBridgePhase (actualBCMarkedOffspringStep m) (t, u)
  let F := actualBCMarkedOffspringCharacteristic (t, u)
  let V := 1 - ‖F‖^2
  have hz : Measurable z := measurable_of_countable _
  have hUnit (m : ℕ × ℕ) : ‖z m‖ = 1 := norm_integerPairBridgePhase _ _
  have he₀ : e ≤ μ.real {(0, 1)} := by
    change e ≤ (actualBCMarkedOffspring {(0, 1)}).toReal
    rw [actualBCMarkedOffspring_atom]
    exact min_le_left _ _
  have he₁ : e ≤ μ.real {(1, 1)} := by
    change e ≤ (actualBCMarkedOffspring {(1, 1)}).toReal
    rw [actualBCMarkedOffspring_atom]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have he₂ : e ≤ μ.real {(2, 0)} := by
    change e ≤ (actualBCMarkedOffspring {(2, 0)}).toReal
    rw [actualBCMarkedOffspring_atom]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hD₁ : e * ‖z (0, 1) - z (1, 1)‖^2 ≤ 4 * V :=
    unitCharacter_two_atom_deficit μ z hz hUnit (0, 1) (1, 1) e he.le he₀ he₁
  have hD₂ : e * ‖z (1, 1) - z (2, 0)‖^2 ≤ 4 * V :=
    unitCharacter_two_atom_deficit μ z hz hUnit (1, 1) (2, 0) e he.le he₁ he₂
  have hDiff₁ : ‖z (0, 1) - z (1, 1)‖^2 = 2 * (1 - Real.cos t) := by
    unfold z
    rw [actualMarkedPhase_eq_exp, actualMarkedPhase_eq_exp, norm_exp_I_sub_exp_I_sq]
    norm_num
  have hDiff₂ : ‖z (1, 1) - z (2, 0)‖^2 = 2 * (1 - Real.cos (u - t)) := by
    unfold z
    rw [actualMarkedPhase_eq_exp, actualMarkedPhase_eq_exp, norm_exp_I_sub_exp_I_sq]
    norm_num
  have hUDiff : |u - t| ≤ Real.pi := by
    have hTri := abs_sub u t
    linarith
  have hT : |t| ≤ Real.pi := ht.trans (by linarith [Real.pi_pos])
  have hLower (x : ℝ) (hx : |x| ≤ Real.pi) : scale * x^2 ≤ e * (1 - Real.cos x) := by
    have hCos := Real.cos_le_one_sub_mul_cos_sq hx
    have h := mul_le_mul_of_nonneg_left (show 2 / Real.pi^2 * x^2 ≤ 1 - Real.cos x by linarith)
      he.le
    simpa only [scale, mul_assoc] using h
  rw [hDiff₁] at hD₁
  rw [hDiff₂] at hD₂
  have hScaleSum : scale * (t^2 + (u - t)^2) ≤ 4 * V := by
    linarith [hLower t hT, hLower (u - t) hUDiff]
  have hNorm : ‖(t, u)‖^2 ≤ t^2 + u^2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |t| |u| with h | h
    · rw [max_eq_right h, sq_abs]
      linarith [sq_nonneg t]
    · rw [max_eq_left h, sq_abs]
      linarith [sq_nonneg u]
  have hBound : ‖(t, u)‖^2 ≤ 3 * (t^2 + (u - t)^2) := by
    nlinarith [sq_nonneg (t - (u - t)), sq_nonneg (u - t)]
  have hV := mul_le_mul_of_nonneg_left hBound hScale.le
  have hDeficit : ‖F‖^2 ≤ 1 - 2 * ((scale / 24) * ‖(t, u)‖^2) := by
    dsimp [V] at hScaleSum
    linarith
  simpa only [neg_mul] using WP.PositiveConvolution.norm_le_exp_of_sq_deficit _ _
    (norm_nonneg F) (mul_nonneg (by positivity : 0 ≤ scale / 24) (sq_nonneg _)) hDeficit

end WP.V5.Brownian.BC.OrdinaryOffspring
