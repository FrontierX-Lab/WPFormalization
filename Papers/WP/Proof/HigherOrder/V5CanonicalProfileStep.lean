import Papers.WP.Proof.HigherOrder.V5NormalizedProfileStep
import Papers.WP.Proof.HigherOrder.V5GevreyLossDomination

/-! The actual current profile is dominated by the constructed v5 E component.
Every hierarchy estimate used as input is strictly below the current order. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_profileAtOrder_gevrey_budget (ρ σ₀ σ₁ K A A₀ : ℝ)
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (hσ₀ : 0 < σ₀)
    (hA : 0 < A) (hσ₁ : σ₀ + A ≤ σ₁) (hA₀ : 0 < A₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 2 ≤ M → 2 * A ≤ M →
      ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ‖ComplexCanonical.kernelA R z‖ ≤ A₀ → ∀ T : ℝ, 1 ≤ T →
      (∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ‖ComplexCanonical.smallW P R z v d‖ ≤
        Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length) →
      ∀ b : ℕ, B + 6 * T * A₀ * Real.exp 1 ≤ (b : ℝ) → ∀ U : Fin 7 → WP.HigherOrder.Series,
      zeroConstant U → formalFixedPoint (gevreyMajorantSystem b) U → (∀ i j, 0 ≤ PowerSeries.coeff j (U i)) →
      ∀ N : ℕ, 1 ≤ N → ∀ F : ComplexCanonical.HierarchyJet,
      (∀ q, PowerSeries.constantCoeff (F.cusp q) = 1) → (∀ q, PowerSeries.constantCoeff (F.genus q) = 1) →
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N - 1 → ∀ v : List ℕ,
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ exponentialOrderScale M a v.length i ^ i *
          PowerSeries.coeff i (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * v.sum)) →
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q →
        ‖PowerSeries.coeff i (F.cusp q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 3)) →
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q →
        ‖PowerSeries.coeff i (F.genus q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 6)) →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ d : List ℕ,
      ‖ComplexCanonical.profileAtOrder P R z F N d‖ ≤ exponentialOrderScale M a d.length N ^ N *
        PowerSeries.coeff N (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * d.sum) := by
  obtain ⟨B₀, hB₀, hraw⟩ := actual_profileAtOrder_lower_order_step ρ σ₀ σ₁ K A A₀ hρ hgap hK hσ₀ hA hσ₁ hA₀
  refine ⟨B₀ + 4, by positivity, ?_⟩
  intro M hM hMA P R z hw hAz T hT hsmall b hb U h0 hfixed hU N hN F hc0 hg0 hprofile hcusp hgenus a ha haA d
  have hbR : B₀ ≤ (b : ℝ) := by nlinarith [mul_nonneg (by positivity : 0 ≤ 6 * T * A₀) (Real.exp_pos 1).le]
  have hb3 : 3 ≤ b := by
    have hb3R : (3 : ℝ) ≤ b := by nlinarith [mul_nonneg (by positivity : 0 ≤ 6 * T * A₀) (Real.exp_pos 1).le]
    exact_mod_cast hb3R
  have hb1 : 1 ≤ b := by omega
  let Q := gevreySolutionUnit U 0
  let E := gevreySolutionUnit U 2
  let C := gevreySolutionUnit U 3
  let G := gevreySolutionUnit U 6
  let L := gevreySolutionLossArgument b U
  have hQ := gevreySolutionUnit_nonnegative U hU 0
  have hE := gevreySolutionUnit_nonnegative U hU 2
  have hC := gevreySolutionUnit_nonnegative U hU 3
  have hG := gevreySolutionUnit_nonnegative U hU 6
  have hZ0 : 0 ≤ exponentialOrderScale M a d.length N := exponentialOrderScale_nonneg (by linarith) ha _ _
  by_cases hd : 1 ≤ d.length
  · let LN := PowerSeries.coeff N (Q * E * PowerSeries.X * C * G)
    let SN := PowerSeries.coeff N (Q * E * (L ^ 2 * gevreySolutionUnit U 1))
    have hX : LN = PowerSeries.coeff (N - 1) (Q * C * G * E) := by
      have hser : Q * E * PowerSeries.X * C * G = PowerSeries.X ^ 1 * (Q * C * G * E) := by ring
      dsimp only [LN]
      rw [hser]
      simpa only [Nat.sub_add_cancel hN] using PowerSeries.coeff_X_pow_mul (Q * C * G * E) 1 (N - 1)
    have hLN : 0 ≤ LN := by rw [hX]; exact coeff_mul_nonneg (coeff_mul_nonneg (coeff_mul_nonneg hQ hC) hG) hE _
    have hSN : 0 ≤ SN := coeff_mul_nonneg (coeff_mul_nonneg hQ hE)
      (coeff_mul_nonneg (coeff_pow_nonneg (gevrey_loss_argument_nonnegative b U hU) 2) (gevreySolutionUnit_nonnegative U hU 1)) N
    have hline : PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * C * G * E) ≤ LN := by
      have h1 := coeff_mul_mono (coeff_pow_nonneg exp_coeff_nonneg 3) hC
        (exp_power_coeff_le_Q b 3 hb3 U h0 hfixed) (fun _ => le_rfl)
      have h2 := coeff_mul_mono (coeff_mul_nonneg (coeff_pow_nonneg exp_coeff_nonneg 3) hC) hG h1 (fun _ => le_rfl)
      exact (coeff_mul_mono (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg exp_coeff_nonneg 3) hC) hG) hE
        h2 (fun _ => le_rfl) (N - 1)).trans_eq hX.symm
    let BB := 3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1
    have hBB : 0 ≤ BB := by dsimp [BB]; positivity
    have hbLoss : 2 * BB ≤ (b : ℝ) := by
      have he := mul_le_mul_of_nonneg_left hAz (by positivity : 0 ≤ 6 * T * Real.exp 1)
      dsimp [BB]
      nlinarith
    have hsep : PowerSeries.coeff N (exponentialSeparatingMajorant N BB E C G) ≤ SN :=
      gevrey_separating_loss_domination b hb1 U h0 hfixed hU BB hBB hbLoss N
    have hbudget : B₀ * (PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * C * G * E) +
        PowerSeries.coeff N (exponentialSeparatingMajorant N BB E C G)) ≤ PowerSeries.coeff N E := by
      have heq : PowerSeries.coeff N E = (b : ℝ) * (LN + SN) := gevrey_profile_coefficient_budget b U h0 hfixed N hN
      rw [heq]
      exact (mul_le_mul_of_nonneg_left (add_le_add hline hsep) hB₀.le).trans
        (mul_le_mul_of_nonneg_right hbR (add_nonneg hLN hSN))
    have hr := hraw M hM hMA P R z hw hAz T hT hsmall N hN F E C G hE hC hG
      (gevreySolutionUnit_coeff_zero U h0 6) hc0 hg0 hprofile hcusp hgenus a ha haA d hd
    have hfac : 0 ≤ exponentialOrderScale M a d.length N ^ N * Real.exp ((σ₀ + a) * d.sum) := by positivity
    calc
      _ ≤ B₀ * exponentialOrderScale M a d.length N ^ N * Real.exp ((σ₀ + a) * d.sum) *
          (PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * C * G * E) +
            PowerSeries.coeff N (exponentialSeparatingMajorant N BB E C G)) := hr
      _ = (exponentialOrderScale M a d.length N ^ N * Real.exp ((σ₀ + a) * d.sum)) *
          (B₀ * (PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * C * G * E) +
            PowerSeries.coeff N (exponentialSeparatingMajorant N BB E C G))) := by ring
      _ ≤ (exponentialOrderScale M a d.length N ^ N * Real.exp ((σ₀ + a) * d.sum)) * PowerSeries.coeff N E :=
        mul_le_mul_of_nonneg_left hbudget hfac
      _ = _ := by ring
  · have hd0 : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst d
    simp only [ComplexCanonical.profileAtOrder, List.length_nil, Finset.range_zero, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hZ0 _) (hE N)) (Real.exp_pos _).le

#print axioms actual_profileAtOrder_gevrey_budget

end WP.HigherOrder.V5
