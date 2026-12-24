import Papers.WP.Proof.HigherOrder.V5ExponentialGenus
import Papers.WP.Proof.HigherOrder.V5GevreyLossDomination

/-! The actual current KdV coefficient, retaining the order/loss allocation. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_genusSeries_gevrey_budget (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (σ₀ σ₁ M a T : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (haM : a ≤ M)
    (hσ : σ₀ + a ≤ σ₁) (hT : 1 ≤ T)
    (hsmall : ∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ‖ComplexCanonical.smallW P R z v d‖ ≤
      Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length)
    (b : ℕ) (hb : Real.exp σ₁ + 4 + 2 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1 ≤ (b : ℝ))
    (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U)
    (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i))
    (N : ℕ) (hN : 1 ≤ N) (F : ComplexCanonical.HierarchyJet) (profiles : List ℕ → PowerSeries ℂ)
    (hprofile : ∀ d : List ℕ,
      ‖PowerSeries.coeff N (profiles d)‖ ≤ exponentialOrderScale M a d.length N ^ N *
        PowerSeries.coeff N (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * d.sum))
    (hcusp : ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q →
      ‖PowerSeries.coeff i (F.cusp q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 3))
    (hgenus : ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q →
      ‖PowerSeries.coeff i (F.genus q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 6))
    (p : ℕ) (hp : 2 ≤ p) :
    ‖PowerSeries.coeff N (ComplexCanonical.genusSeries P R z F profiles N p)‖ ≤
      exponentialOrderScale M a p N ^ N * PowerSeries.coeff N (gevreySolutionUnit U 4) := by
  let Z := exponentialOrderScale M a p N
  let Q := gevreySolutionUnit U 0
  let E := gevreySolutionUnit U 2
  let C := gevreySolutionUnit U 3
  let G := gevreySolutionUnit U 6
  let L := gevreySolutionLossArgument b U
  let BB := T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1
  have hBB : 0 ≤ BB := by dsimp [BB]; positivity
  have hb1 : 1 ≤ b := by
    have hbR : (1 : ℝ) ≤ b := by linarith [Real.exp_pos σ₁]
    exact_mod_cast hbR
  have hE := gevreySolutionUnit_nonnegative U hU 2
  have hC := gevreySolutionUnit_nonnegative U hU 3
  have hG := gevreySolutionUnit_nonnegative U hU 6
  have hZ : 0 ≤ Z := exponentialOrderScale_nonneg hM ha p N
  have hS : ((p + N : ℕ) : ℝ) ≤ Z := by
    have hi : (N : ℝ) ≤ M * N / a := (le_div_iff₀ ha).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right haM (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    dsimp [Z, exponentialOrderScale]
    push_cast
    linarith
  have hprof : ‖PowerSeries.coeff N (profiles (1 :: List.replicate (p - 1) 0))‖ ≤
      Z ^ N * PowerSeries.coeff N E * Real.exp σ₁ := by
    have hh := hprofile (1 :: List.replicate (p - 1) 0)
    have hlen : (1 :: List.replicate (p - 1) 0).length = p := by simp; omega
    have hsum : (1 :: List.replicate (p - 1) 0).sum = 1 := by simp
    rw [hlen, hsum, Nat.cast_one, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσ) (mul_nonneg (pow_nonneg hZ _) (hE N)))
  have hcu (loss q i : ℕ) (hl : 1 ≤ loss) (hlN : loss ≤ N) (hq : 1 ≤ q) (hqp : q ≤ p + loss) (hi : i + loss ≤ N) :
      ‖PowerSeries.coeff i (F.cusp q)‖ ≤ Z ^ i * PowerSeries.coeff i C := by
    exact (hcusp i (by omega) q hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM ha _ _)
        (shifted_marking_order_scale_le ha haM hqp (by omega)) i) (hC i))
  have hge (loss q i : ℕ) (hl : 1 ≤ loss) (hlN : loss ≤ N) (hq : 1 ≤ q) (hqp : q ≤ p + loss) (hi : i + loss ≤ N) :
      ‖PowerSeries.coeff i (F.genus q)‖ ≤ Z ^ i * PowerSeries.coeff i G := by
    exact (hgenus i (by omega) q hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM ha _ _)
        (shifted_marking_order_scale_le ha haM hqp (by omega)) i) (hG i))
  have hr := actual_genusSeries_exponential_majorant P R z F profiles N p Z T σ₁ hp hS hT hsmall E C G hE hC hG hprof hcu hge
  have hdom := gevrey_genus_loss_domination b hb1 U h0 hfixed hU BB hBB (by dsimp [BB]; linarith [Real.exp_pos σ₁]) N
  have hnonneg := coeff_mul_nonneg
    (coeff_mul_nonneg (gevreySolutionUnit_nonnegative U hU 0) (gevrey_loss_argument_nonnegative b U hU))
    (gevreySolutionUnit_nonnegative U hU 1) N
  have hbudget := (gevrey_scalar_coefficient_budgets b U h0 hfixed N hN).2.1
  have hco : PowerSeries.coeff N (PowerSeries.C (Real.exp σ₁) * E + PowerSeries.C 3 * exponentialGenusMajorant N BB C G) ≤
      PowerSeries.coeff N (gevreySolutionUnit U 4) := by
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hbudget]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith : Real.exp σ₁ ≤ b) (hE N))
      ((mul_le_mul_of_nonneg_left hdom (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos σ₁] : (3 : ℝ) ≤ b) hnonneg))
  exact hr.trans (mul_le_mul_of_nonneg_left hco (pow_nonneg hZ _))

#print axioms actual_genusSeries_gevrey_budget
end WP.HigherOrder.V5
