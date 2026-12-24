import Papers.WP.Proof.HigherOrder.V5ExponentialDescent
import Papers.WP.Proof.HigherOrder.V5GevreyMajorantBudgets

/-! The actual one-marking descent in the same constructed majorant system. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_descendGenus_gevrey_budget (M a : ℝ) (hM : 0 < M) (ha : 0 < a) (haM : 2 * a ≤ M)
    (b : ℕ) (hb : Real.exp 1 ≤ (b : ℝ))
    (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U)
    (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i))
    (N : ℕ) (hN : 1 ≤ N) (cusps : ℕ → PowerSeries ℂ) (next : PowerSeries ℂ)
    (hc0 : PowerSeries.constantCoeff (cusps 1) = 1)
    (hnext : ∀ i : ℕ, i ≤ N → ‖PowerSeries.coeff i next‖ ≤ exponentialOrderScale M a 2 i ^ i *
      PowerSeries.coeff i (gevreySolutionUnit U 4))
    (hcusp : ∀ i : ℕ, i ≤ N → ∀ q : ℕ, 1 ≤ q →
      ‖PowerSeries.coeff i (cusps q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 3)) :
    ‖PowerSeries.coeff N (ComplexCanonical.descendGenus cusps next 1)‖ ≤
      exponentialOrderScale M a 1 N ^ N * PowerSeries.coeff N (gevreySolutionUnit U 6) := by
  let Z := exponentialOrderScale M a 1 N
  let Q := gevreySolutionUnit U 0
  let H := gevreySolutionUnit U 4
  let C := gevreySolutionUnit U 3
  let W := gevreySolutionUnit U 5
  have haM' : a ≤ M := by linarith
  have hZ : 0 ≤ Z := exponentialOrderScale_nonneg hM.le ha _ _
  have hS : (N : ℝ) ≤ Z + 2 := by linarith [order_le_exponentialOrderScale (p := 1) (j := N) ha haM']
  have hz (q i : ℕ) (hq : q ≤ 3) (hi : i ≤ N) : exponentialOrderScale M a q i ≤ Z + 2 := by
    have hm := exponentialOrderScale_mono hM.le ha hq hi
    have heq : exponentialOrderScale M a 3 N = Z + 2 := by dsimp [Z, exponentialOrderScale]; norm_num; ring
    rwa [heq] at hm
  have hH := gevreySolutionUnit_nonnegative U hU 4
  have hC := gevreySolutionUnit_nonnegative U hU 3
  have hn (i : ℕ) (hi : i ≤ N) : ‖PowerSeries.coeff i next‖ ≤ (Z + 2) ^ i * PowerSeries.coeff i H :=
    (hnext i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM.le ha _ _) (hz 2 i (by omega) hi) i) (hH i))
  have hc (q : ℕ) (hq : 1 ≤ q) (hq3 : q ≤ 3) (i : ℕ) (hi : i ≤ N) :
      ‖PowerSeries.coeff i (cusps q)‖ ≤ (Z + 2) ^ i * PowerSeries.coeff i C :=
    (hcusp i hi q hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM.le ha _ _) (hz q i hq3 hi) i) (hC i))
  have hC0 : PowerSeries.constantCoeff C = 1 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using gevreySolutionUnit_coeff_zero U h0 3
  have hr := actual_descendGenus_one_single_weight cusps next H C (Z + 2) N hS hH hC hC0 hc0 hn
    (hc 1 (by omega) (by omega)) (hc 3 (by omega) (by omega))
  have hW : ComplexCanonical.inverseUnitMajorant C = W := by
    exact (gevreyMajorant_resolvents b U h0 hfixed).2.2.symm
  rw [hW] at hr
  have hb1 : 1 ≤ b := by
    have hh : (1 : ℝ) ≤ b := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hb
    exact_mod_cast hh
  have hcoef : PowerSeries.coeff N ((PowerSeries.exp ℝ) * H * C * W) ≤ PowerSeries.coeff N (Q * H * C * W) := by
    have hq := exp_power_coeff_le_Q b 1 hb1 U h0 hfixed
    simp only [pow_one] at hq
    have hm := coeff_mul_mono exp_coeff_nonneg hH hq (fun _ => le_rfl)
    have hm' := coeff_mul_mono (coeff_mul_nonneg exp_coeff_nonneg hH) hC hm (fun _ => le_rfl)
    exact coeff_mul_mono (coeff_mul_nonneg (coeff_mul_nonneg exp_coeff_nonneg hH) hC)
      (gevreySolutionUnit_nonnegative U hU 5) hm' (fun _ => le_rfl) N
  have hcoef0 := coeff_mul_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg (gevreySolutionUnit_nonnegative U hU 0) hH) hC)
    (gevreySolutionUnit_nonnegative U hU 5) N
  have hp : (Z + 2) ^ N ≤ Z ^ N * Real.exp 1 :=
    (parent_add_two_pow_bound (p := 1) hM ha hN le_rfl).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_one hM).mpr haM)) (pow_nonneg hZ _))
  have heq := (gevrey_scalar_coefficient_budgets b U h0 hfixed N hN).2.2
  rw [heq]
  calc
    _ ≤ (Z ^ N * Real.exp 1) * PowerSeries.coeff N (Q * H * C * W) := hr.trans
      (mul_le_mul hp hcoef
        (coeff_mul_nonneg (coeff_mul_nonneg (coeff_mul_nonneg exp_coeff_nonneg hH) hC)
          (gevreySolutionUnit_nonnegative U hU 5) N) (by positivity))
    _ ≤ Z ^ N * (b : ℝ) * PowerSeries.coeff N (Q * H * C * W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pow_nonneg hZ _)) hcoef0
    _ = _ := by ring

#print axioms actual_descendGenus_gevrey_budget
end WP.HigherOrder.V5
