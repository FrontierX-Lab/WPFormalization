import Papers.WP.Proof.HigherOrder.V5SeparatingShiftedFactor

/-! Already proved selected-radius coefficients and the precise strict-order
actual four-stage hypotheses used in retained separating products. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma selected_actual_coefficients_ge_one (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log mergerKernelRadius) :
    ∃ C B Mc : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ 0 < Mc ∧
      (∀ i : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |profileCoefficient P Y d i| ≤ C * B ^ i * (d.length + Mc * i) ^ i * Real.exp (σ * d.sum)) ∧
      (∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i) := by
  obtain ⟨C₀, B₀, Mc, hC₀, hB₀, hMc, hp, hs⟩ := selected_actual_gevrey_coefficients P σ hσ hσρ
  let C := max C₀ 1
  let B := max B₀ 1
  have hbase (i : ℕ) : C₀ * B₀ ^ i ≤ C * B ^ i :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hB₀.le (le_max_left _ _) i) (pow_nonneg hB₀.le i) (by dsimp [C]; positivity)
  refine ⟨C, B, Mc, le_max_right _ _, le_max_right _ _, hMc, ?_, ?_⟩
  · intro i d hd Y hY
    exact (hp i d hd Y hY).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbase i) (by positivity)) (Real.exp_pos _).le)
  · intro i p hp Y hY
    exact (hs i p hp Y hY).trans (mul_le_mul_of_nonneg_right (hbase i) (by positivity))

lemma scalar_lower_order_exponential_bounds
    (P : PsiTheory) (M A σ₁ a : ℝ) (ha : 0 < a) (haA : a ≤ A)
    (L : ℕ) (E : ℕ → ℝ)
    (hprev : ∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
      ExponentialRemainderStage P M A σ₁ s q (E q))
    (g p q : ℕ) (hp : 1 ≤ p) (hs : Stable g p) (hh : 1 ≤ complexity g p)
    (hq : 1 ≤ q) (hqL : q < L) (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    |cuspCorrection P g p Y - truncationValue (formalCusp P Y p) q (1 / (complexity g p : ℝ))| ≤
        E q * exponentialOrderScale M a p q ^ q / (complexity g p : ℝ) ^ q ∧
    |genusCorrection P g p Y - truncationValue (formalGenus P Y p) q (1 / (complexity g p : ℝ))| ≤
        E q * exponentialOrderScale M a p q ^ q / (complexity g p : ℝ) ^ q := by
  constructor
  · have hc := hprev q hq hqL 1
    change ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A q (E q) at hc
    exact hc a ha haA g p trivial hp hs hh Y hY
  · by_cases hp1 : p = 1
    · have hc := hprev q hq hqL 3
      change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => p = 1) M A q (E q) at hc
      exact hc a ha haA g p hp1 hp hs hh Y hY
    · have hc := hprev q hq hqL 2
      change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => 2 ≤ p) M A q (E q) at hc
      exact hc a ha haA g p (by omega) hp hs hh Y hY

lemma shifted_profile_geometric_remainder
    (x E ED C B : ℝ) (f : Series) (q L : ℕ) (hqL : q ≤ L)
    (c r S h : ℝ) (hr : 0 ≤ r) (hc : |c| ≤ r) (hS : (L : ℝ) ≤ S)
    (hh : 0 < h) (hrh : 2 * r ≤ h) (hLh : (L : ℝ) / h ≤ 1)
    (hE : 0 ≤ E) (hED : 0 ≤ ED) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hf : ∀ i : ℕ, i < q → |PowerSeries.coeff i f| ≤ C * B ^ i * S ^ i * ED)
    (hx : |x - truncationValue f q (1 / (h - c))| ≤ E * ED * S ^ q / (h - c) ^ q) :
    |x - truncationValue (complexityShift c f) q (1 / h)| ≤
      (1 + C) * Real.exp (3 * r) * S ^ q / h ^ q * (E + (2 * B) ^ q) * ED := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hb := actual_shifted_remainder_single_weight x (E * ED) f (fun i => C * B ^ i * ED) q L hqL
    c r S h 1 hr hc hS hh hrh hLh (mul_nonneg hE hED) (by intro i; positivity)
    (by intro i hi; exact (hf i hi).trans_eq (by ring)) hx
  norm_num only at hb
  have hsum : (∑ i ∈ Finset.range q, C * B ^ i * ED) = ED * (∑ i ∈ Finset.range q, C * B ^ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by ring)
  rw [hsum] at hb
  have hbudget : (∑ i ∈ Finset.range q, C * B ^ i) ≤ C * (2 * B) ^ q := by
    simpa only [max_eq_left hB] using finite_geometric_budget C B hC0 hB0 q
  have hinner : E * ED + ED * (∑ i ∈ Finset.range q, C * B ^ i) ≤
      (1 + C) * (E + (2 * B) ^ q) * ED := by
    have ht := mul_le_mul_of_nonneg_left hbudget hED
    have hu : 0 ≤ (2 * B) ^ q := by positivity
    nlinarith [mul_nonneg hC0 hE, mul_nonneg (mul_nonneg hC0 hE) hED, mul_nonneg hu hED]
  exact hb.trans ((mul_le_mul_of_nonneg_left hinner (show 0 ≤ Real.exp (3 * r) * S ^ q / h ^ q by positivity)).trans_eq (by ring))

#print axioms selected_actual_coefficients_ge_one
#print axioms scalar_lower_order_exponential_bounds
#print axioms shifted_profile_geometric_remainder
end WP.HigherOrder.V5
