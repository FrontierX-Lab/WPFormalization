import Papers.WP.Proof.HigherOrder.V5GevreyMajorantSystem
import Papers.WP.Proof.HigherOrder.PositiveSeriesBounds

/-! Exact coefficient budgets and unit-series comparisons for the v5 majorant. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma gevreySolutionUnit_coeff_zero (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U) (i : Fin 7) :
    PowerSeries.coeff 0 (gevreySolutionUnit U i) = 1 := by
  have hz : PowerSeries.constantCoeff (U i) = 0 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using h0 i
  simp [gevreySolutionUnit, hz]

lemma gevreySolutionUnit_nonnegative (U : Fin 7 → WP.HigherOrder.Series)
    (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i)) (i : Fin 7) (j : ℕ) :
    0 ≤ PowerSeries.coeff j (gevreySolutionUnit U i) := by
  rw [gevreySolutionUnit, map_add]
  exact add_nonneg (by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num) (hU i j)

lemma coeff_le_mul_unit_right (F G : WP.HigherOrder.Series)
    (hF : ∀ i, 0 ≤ PowerSeries.coeff i F) (hG : ∀ i, 0 ≤ PowerSeries.coeff i G)
    (hG0 : PowerSeries.coeff 0 G = 1) (n : ℕ) :
    PowerSeries.coeff n F ≤ PowerSeries.coeff n (F * G) := by
  rw [PowerSeries.coeff_mul]
  have hb := Finset.single_le_sum (a := (n, 0))
    (fun ij (_ : ij ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ))) => mul_nonneg (hF ij.1) (hG ij.2))
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show n + 0 = n by omega))
  simpa only [hG0, mul_one] using hb

lemma unit_power_coeff_mono (F : WP.HigherOrder.Series)
    (hF : ∀ i, 0 ≤ PowerSeries.coeff i F) (hF0 : PowerSeries.coeff 0 F = 1)
    (a b n : ℕ) (hab : a ≤ b) :
    PowerSeries.coeff n (F ^ a) ≤ PowerSeries.coeff n (F ^ b) := by
  have h0 (k : ℕ) : PowerSeries.coeff 0 (F ^ k) = 1 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff, hF0, one_pow] using
      (map_pow (PowerSeries.constantCoeff : WP.HigherOrder.Series →+* ℝ) F k)
  have hb := coeff_le_mul_unit_right (F ^ a) (F ^ (b - a)) (coeff_pow_nonneg hF a)
    (coeff_pow_nonneg hF _) (h0 _) n
  simpa only [← pow_add, Nat.add_sub_of_le hab] using hb

lemma gevrey_Q_coeff (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U)
    (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (n : ℕ) :
    PowerSeries.coeff n (gevreySolutionUnit U 0) = (b : ℝ) ^ n := by
  rw [(gevreyMajorant_resolvents b U h0 hfixed).1]
  have h := inverse_linear_pow_coeff (b : ℝ) 1 n (by omega)
  simpa only [pow_one, show 1 + n - 1 = n by omega, Nat.choose_self, Nat.cast_one, one_mul] using h

lemma gevrey_geom_le_Q (b : ℕ) (hb : 1 ≤ b) (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U)
    (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (n : ℕ) :
    PowerSeries.coeff n geometricMajorant ≤ PowerSeries.coeff n (gevreySolutionUnit U 0) := by
  rw [geometricMajorant_coeff, gevrey_Q_coeff b U h0 hfixed]
  exact one_le_pow₀ (by exact_mod_cast hb)

lemma exp_power_coeff_le_Q (b k : ℕ) (hb : k ≤ b) (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U)
    (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℝ) ^ k) ≤ PowerSeries.coeff n (gevreySolutionUnit U 0) := by
  rw [gevrey_Q_coeff b U h0 hfixed, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale]
  have he := exp_coeff_le_geometricMajorant n
  rw [geometricMajorant_coeff] at he
  calc
    _ ≤ (k : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hb) n

lemma gevrey_descent_dominates_high_genus (b : ℕ) (hb : 1 ≤ b) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U)
    (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i)) (n : ℕ) :
    PowerSeries.coeff n (gevreySolutionUnit U 4) ≤ PowerSeries.coeff n (gevreySolutionUnit U 6) := by
  by_cases hn : n = 0
  · subst n
    rw [gevreySolutionUnit_coeff_zero U h0 4, gevreySolutionUnit_coeff_zero U h0 6]
  have hn0 : n ≠ 0 := hn
  let Q := gevreySolutionUnit U 0
  let H := gevreySolutionUnit U 4
  let C := gevreySolutionUnit U 3
  let W := gevreySolutionUnit U 5
  have hQ := gevreySolutionUnit_nonnegative U hU 0
  have hH := gevreySolutionUnit_nonnegative U hU 4
  have hC := gevreySolutionUnit_nonnegative U hU 3
  have hW := gevreySolutionUnit_nonnegative U hU 5
  have hcompare : PowerSeries.coeff n H ≤ PowerSeries.coeff n (Q * H * C * W) := by
    have h1 := coeff_le_mul_unit_right H Q hH hQ (gevreySolutionUnit_coeff_zero U h0 0) n
    have h2 := coeff_le_mul_unit_right (Q * H) C (coeff_mul_nonneg hQ hH) hC
      (gevreySolutionUnit_coeff_zero U h0 3) n
    have h3 := coeff_le_mul_unit_right (Q * H * C) W (coeff_mul_nonneg (coeff_mul_nonneg hQ hH) hC) hW
      (gevreySolutionUnit_coeff_zero U h0 5) n
    rw [mul_comm H Q] at h1
    exact h1.trans (h2.trans h3)
  obtain ⟨_hq, _hv, _he, _hc, _hh, _hw, hG⟩ := gevreyMajorant_fixed_equations b U h0 hfixed
  have hbudget : PowerSeries.coeff n (gevreySolutionUnit U 6) = (b : ℝ) * PowerSeries.coeff n (Q * H * C * W) := by
    rw [hG, map_add, PowerSeries.coeff_C_mul, map_sub]
    simp only [PowerSeries.coeff_one, if_neg hn0, zero_add, sub_zero]
    rfl
  rw [hbudget]
  exact hcompare.trans (by
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbR
      (coeff_mul_nonneg (coeff_mul_nonneg (coeff_mul_nonneg hQ hH) hC) hW n))

lemma gevrey_scalar_coefficient_budgets (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (n : ℕ) (hn : 1 ≤ n) :
    let Q := gevreySolutionUnit U 0
    let E := gevreySolutionUnit U 2
    let C := gevreySolutionUnit U 3
    let H := gevreySolutionUnit U 4
    let W := gevreySolutionUnit U 5
    let L := gevreySolutionLossArgument b U
    PowerSeries.coeff n C = (b : ℝ) * PowerSeries.coeff n (Q * E) ∧
    PowerSeries.coeff n H = (b : ℝ) * PowerSeries.coeff n E +
      (b : ℝ) * PowerSeries.coeff n (Q * L * gevreySolutionUnit U 1) ∧
    PowerSeries.coeff n (gevreySolutionUnit U 6) = (b : ℝ) * PowerSeries.coeff n (Q * H * C * W) := by
  obtain ⟨_hq, _hv, _he, hc, hh, _hw, hg⟩ := gevreyMajorant_fixed_equations b U h0 hfixed
  have hn0 : n ≠ 0 := by omega
  constructor
  · rw [hc, map_add, PowerSeries.coeff_C_mul, map_sub]
    simp [PowerSeries.coeff_one, hn0]
  constructor
  · rw [hh, map_add, map_add, PowerSeries.coeff_C_mul, map_sub]
    simp only [PowerSeries.coeff_one, if_neg hn0, zero_add, sub_zero]
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul]
    rw [mul_assoc]
  · rw [hg, map_add, PowerSeries.coeff_C_mul, map_sub]
    simp [PowerSeries.coeff_one, hn0]

lemma gevrey_profile_coefficient_budget (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (n : ℕ) (hn : 1 ≤ n) :
    let Q := gevreySolutionUnit U 0
    let E := gevreySolutionUnit U 2
    let C := gevreySolutionUnit U 3
    let G := gevreySolutionUnit U 6
    let L := gevreySolutionLossArgument b U
    PowerSeries.coeff n E = (b : ℝ) *
      (PowerSeries.coeff n (Q * E * PowerSeries.X * C * G) +
        PowerSeries.coeff n (Q * E * (L ^ 2 * gevreySolutionUnit U 1))) := by
  have hE := (gevreyMajorant_fixed_equations b U h0 hfixed).2.2.1
  let Q := gevreySolutionUnit U 0
  let E := gevreySolutionUnit U 2
  let C := gevreySolutionUnit U 3
  let G := gevreySolutionUnit U 6
  let L := gevreySolutionLossArgument b U
  have hser : PowerSeries.C (b : ℝ) * Q * E *
      (PowerSeries.X * C * G + L ^ 2 * gevreySolutionUnit U 1) =
      PowerSeries.C (b : ℝ) * (Q * E * PowerSeries.X * C * G + Q * E * (L ^ 2 * gevreySolutionUnit U 1)) := by ring
  have hb := congrArg (PowerSeries.coeff n) hE
  rw [hser, map_add, PowerSeries.coeff_C_mul, map_add] at hb
  have hn0 : n ≠ 0 := by omega
  simpa only [PowerSeries.coeff_one, if_neg hn0, zero_add] using hb

#print axioms gevrey_descent_dominates_high_genus
#print axioms gevrey_scalar_coefficient_budgets
#print axioms gevrey_profile_coefficient_budget

end WP.HigherOrder.V5
