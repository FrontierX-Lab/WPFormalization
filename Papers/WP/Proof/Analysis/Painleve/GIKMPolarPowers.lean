import Papers.WP.Proof.Analysis.Painleve.BorelPICoefficientIdentification
import Papers.WP.Proof.Analysis.Painleve.GIKMPolarCoordinate

/-! Exact original polar powers and the original rotated PI coordinate, with
unwrapped GIKM angles and the original positive action. -/
noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open WP.External.PainleveAnalytic

lemma polarPower_eq_exp (t φ p : ℝ) (ht : 0 < t) :
    polarPower t φ p = Complex.exp ((p : ℂ) *
      ((Real.log t : ℂ) + Complex.I * (φ : ℂ))) := by
  unfold polarPower
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma polarPower_ne_zero (t φ p : ℝ) (ht : 0 < t) : polarPower t φ p ≠ 0 := by
  rw [polarPower_eq_exp t φ p ht]
  exact Complex.exp_ne_zero _

lemma polarPower_mul (t φ p q : ℝ) (ht : 0 < t) :
    polarPower t φ p * polarPower t φ q = polarPower t φ (p + q) := by
  rw [polarPower_eq_exp t φ p ht, polarPower_eq_exp t φ q ht,
    polarPower_eq_exp t φ (p + q) ht, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma polarPower_div (t φ p q : ℝ) (ht : 0 < t) :
    polarPower t φ p / polarPower t φ q = polarPower t φ (p - q) := by
  rw [polarPower_eq_exp t φ p ht, polarPower_eq_exp t φ q ht,
    polarPower_eq_exp t φ (p - q) ht, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma polarPower_nat_pow (t φ p : ℝ) (n : ℕ) (ht : 0 < t) :
    polarPower t φ p ^ n = polarPower t φ (p * n) := by
  rw [polarPower_eq_exp t φ p ht, polarPower_eq_exp t φ (p * n) ht,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma polarPower_norm (t φ p : ℝ) (ht : 0 < t) :
    ‖polarPower t φ p‖ = Real.rpow t p := by
  unfold polarPower
  simp only [Real.rpow_eq_pow]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht p), Complex.norm_exp]
  simp

lemma inversePolar_eq_polarPower (t φ : ℝ) (ht : 0 < t) :
    inversePolar t φ = (PainleveRotatedNative.action : ℂ) * polarPower t φ (5 / 4) := by
  rw [polarPower_eq_exp t φ (5 / 4) ht]
  unfold inversePolar
  norm_num

lemma fifthRoot_inversePolar_square (t φ : ℝ) (ht : 0 < t)
    (hlo : -6 * Real.pi / 5 < φ) (hhi : φ < 2 * Real.pi / 5) :
    PainleveRotatedNative.fifthRoot PainleveBorel.quarterBranch (inversePolar t φ) ^ 2 =
      polarPower t φ (1 / 2) := by
  rw [fifthRoot_inversePolar t φ hlo hhi, ← Complex.exp_nat_mul,
    polarPower_eq_exp t φ (1 / 2) ht]
  congr 1
  push_cast
  ring

lemma fifthRoot_inversePolar_norm_square (t φ : ℝ) (ht : 0 < t)
    (hlo : -6 * Real.pi / 5 < φ) (hhi : φ < 2 * Real.pi / 5) :
    ‖PainleveRotatedNative.fifthRoot PainleveBorel.quarterBranch (inversePolar t φ)‖ ^ 2 =
      Real.rpow t (1 / 2) := by
  rw [← norm_pow, fifthRoot_inversePolar_square t φ ht hlo hhi, polarPower_norm t φ _ ht]

lemma scaled_native_monomial (g : ℕ) (t φ : ℝ) (ht : 0 < t)
    (hlo : -6 * Real.pi / 5 < φ) (hhi : φ < 2 * Real.pi / 5) :
    ((PainleveRotatedNative.action : ℂ) ^ (2 * g) / inversePolar t φ ^ (2 * g)) *
      PainleveRotatedNative.fifthRoot PainleveBorel.quarterBranch (inversePolar t φ) ^ 2 =
        polarPower t φ (1 / 2 - 5 * (g : ℝ) / 2) := by
  have ha : (PainleveRotatedNative.action : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr PainleveRotatedNative.action_pos.ne'
  rw [fifthRoot_inversePolar_square t φ ht hlo hhi, inversePolar_eq_polarPower t φ ht,
    mul_pow, polarPower_nat_pow t φ _ _ ht]
  push_cast
  calc
    _ = polarPower t φ (1 / 2) / polarPower t φ ((5 / 4 : ℝ) * (2 * g)) := by
      field_simp [ha, polarPower_ne_zero t φ ((5 / 4 : ℝ) * (2 * g)) ht]
    _ = _ := by
      rw [polarPower_div t φ _ _ ht]
      congr 1
      ring

end WP.Analysis.PainleveGIKMActual
