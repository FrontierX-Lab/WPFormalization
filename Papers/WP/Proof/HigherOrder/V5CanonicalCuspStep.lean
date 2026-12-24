import Papers.WP.Proof.HigherOrder.V5ExponentialCusp
import Papers.WP.Proof.HigherOrder.V5GevreyMajorantBudgets

/-! The actual current dilaton coefficient uses only the current profile prefix. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_cuspSeries_gevrey_budget (ρ σ₀ σ₁ K A A₀ : ℝ)
    (hρ : 1 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (hσ₀ : 0 < σ₀)
    (hA : 0 < A) (hσ₁ : σ₀ + A ≤ σ₁) (hA₀ : 0 < A₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 2 ≤ M → 2 * A ≤ M →
      ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexDilatonCoefficient R l z‖ ≤ K / ρ ^ l) →
      ‖(ComplexCanonical.kernelA R z)⁻¹‖ ≤ A₀ →
      ∀ b : ℕ, B ≤ (b : ℝ) → ∀ U : Fin 7 → WP.HigherOrder.Series,
      zeroConstant U → formalFixedPoint (gevreyMajorantSystem b) U → (∀ i j, 0 ≤ PowerSeries.coeff j (U i)) →
      ∀ N : ℕ, 1 ≤ N → ∀ profiles : List ℕ → PowerSeries ℂ,
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N → ∀ d : List ℕ,
        ‖PowerSeries.coeff i (profiles d)‖ ≤ exponentialOrderScale M a d.length i ^ i *
          PowerSeries.coeff i (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * d.sum)) →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff N (ComplexCanonical.cuspSeries R z profiles p)‖ ≤
        exponentialOrderScale M a p N ^ N * PowerSeries.coeff N (gevreySolutionUnit U 3) := by
  obtain ⟨C₀, hC₀, hraw⟩ := actual_cuspSeries_exponential_majorant (lt_trans (by norm_num) hρ) hgap hK
  refine ⟨C₀ * A₀ * Real.exp σ₁ * Real.exp 1 + 2, by positivity, ?_⟩
  intro M hM hMA R z hw hAi b hb U h0 hfixed hU N hN profiles hprofile a ha haA p hp
  have hM0 : 0 < M := by linarith
  have haM : a ≤ M := by linarith
  have hb1 : 1 ≤ b := by
    have hbR : (1 : ℝ) ≤ b := by
      have hn : 0 ≤ C₀ * A₀ * Real.exp σ₁ * Real.exp 1 := by positivity
      linarith
    exact_mod_cast hbR
  let Z := exponentialOrderScale M a p N
  let E := gevreySolutionUnit U 2
  let Q := gevreySolutionUnit U 0
  have hZ : 0 ≤ Z := exponentialOrderScale_nonneg hM0.le ha p N
  have hE := gevreySolutionUnit_nonnegative U hU 2
  have hQ := gevreySolutionUnit_nonnegative U hU 0
  have hNS : (N : ℝ) ≤ Z + 1 := by linarith [order_le_exponentialOrderScale (p := p) (j := N) ha haM]
  have hw' (l : ℕ) : ‖ComplexCanonical.bCoeff R z (l + 1)‖ ≤ K / ρ ^ l := by
    have hpow : ρ ^ l ≤ ρ ^ (l + 1) := by simpa only [pow_succ] using le_mul_of_one_le_right (pow_nonneg (by linarith : 0 ≤ ρ) _) hρ.le
    exact (hw (l + 1)).trans (div_le_div_of_nonneg_left hK.le (pow_pos (by linarith : 0 < ρ) _) hpow)
  have hlocal (i : ℕ) (hi : i ≤ N) (l : ℕ) :
      ‖PowerSeries.coeff i (profiles ((l + 1) :: List.replicate p 0))‖ ≤
        (Z + 1) ^ i * PowerSeries.coeff i E * Real.exp ((σ₀ + a) * (l + 1 : ℕ)) := by
    have hz := exponentialOrderScale_mono hM0.le ha (p := p + 1) (q := p + 1) le_rfl hi
    have heq : exponentialOrderScale M a (p + 1) N = Z + 1 := by dsimp [Z, exponentialOrderScale]; push_cast; ring
    rw [heq] at hz
    have hv := hprofile a ha haA i hi ((l + 1) :: List.replicate p 0)
    simp only [List.length_cons, List.length_replicate, List.sum_cons, List.sum_replicate, mul_zero, add_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM0.le ha _ _) hz i) (hE i))
      (Real.exp_pos _).le)
  have hr := hraw R z hw' (σ₀ + a) (Z + 1) N (by linarith) (by linarith) hNS profiles E hE p hlocal
  have hpow := parent_add_one_pow_bound (p := p) hM0 ha hN le_rfl
  have hpow' : (Z + 1) ^ N ≤ Z ^ N * Real.exp 1 := hpow.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_one hM0).mpr haM)) (pow_nonneg hZ _))
  have hcoef : PowerSeries.coeff N ((PowerSeries.exp ℝ) * E) ≤ PowerSeries.coeff N (Q * E) := by
    have hq := exp_power_coeff_le_Q b 1 hb1 U h0 hfixed
    simp only [pow_one] at hq
    exact coeff_mul_mono exp_coeff_nonneg hE hq (fun _ => le_rfl) N
  have hqe : 0 ≤ PowerSeries.coeff N (Q * E) := coeff_mul_nonneg hQ hE N
  have heq := (gevrey_scalar_coefficient_budgets b U h0 hfixed N hN).1
  change PowerSeries.coeff N (gevreySolutionUnit U 3) = (b : ℝ) * PowerSeries.coeff N (Q * E) at heq
  rw [heq]
  calc
    _ ≤ C₀ * A₀ * (Z ^ N * Real.exp 1) * PowerSeries.coeff N (Q * E) * Real.exp σ₁ := by
      apply hr.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAi hC₀.le) hpow'
          (pow_nonneg (by linarith : 0 ≤ Z + 1) _) (by positivity)) hcoef
          (coeff_mul_nonneg exp_coeff_nonneg hE N) (by positivity)) (Real.exp_pos _).le
    _ = Z ^ N * (C₀ * A₀ * Real.exp σ₁ * Real.exp 1) * PowerSeries.coeff N (Q * E) := by ring
    _ ≤ Z ^ N * (b : ℝ) * PowerSeries.coeff N (Q * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : C₀ * A₀ * Real.exp σ₁ * Real.exp 1 ≤ b)
        (pow_nonneg hZ _)) hqe
    _ = _ := by ring

#print axioms actual_cuspSeries_gevrey_budget
end WP.HigherOrder.V5
