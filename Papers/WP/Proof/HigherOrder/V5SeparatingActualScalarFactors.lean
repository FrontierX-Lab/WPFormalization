import Papers.WP.Proof.HigherOrder.V5SeparatingActualInputs
import Papers.WP.Proof.HigherOrder.V5SeparatingProductBudget
import Papers.WP.Proof.Marked.UniformCorrectionBounds

/-! Genuine individual C.14 factors at their own stable states. Their
strict-order actual errors use only the linear loss window and four-stage
induction data, not a whole ratio or separating remainder premise. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma loss_exponential_cost_le_pow (D c : ℝ) (hD : 1 ≤ D) (r : ℕ) (hr : 1 ≤ r) :
    D * Real.exp (c * r) ≤ (D * Real.exp c) ^ r := by
  have hpow : D ≤ D ^ r := by simpa only [pow_one] using pow_le_pow_right₀ hD hr
  have he : Real.exp (c * r) = Real.exp c ^ r := by
    simpa only [mul_comm] using Real.exp_nat_mul c r
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (Real.exp_pos c).le r)

lemma actual_large_ratio_factors_linear_uniform (P : PsiTheory) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ g p j s : ℕ, j ≤ g → s < p → Stable (g - j) (p - s) →
      ∀ Y ∈ Icc (0 : ℝ) y₀, 2 * ((2 * j + s : ℕ) : ℝ) ≤ (complexity g p : ℝ) →
      ∀ k : ℕ, k < (2 * j + s) + j → |actualLargeRatioFactor P g p j s Y k| ≤ V := by
  obtain ⟨X, hX, hscalar⟩ := scalar_corrections_abs_uniform P
  refine ⟨max 1 (2 * X), le_max_left _ _, ?_⟩
  intro g p j s hj hs hstable Y hY hlin k hk
  have hp : 1 ≤ p := by omega
  have hh : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity Stable at *; omega)
  by_cases hkr : k < 2 * j + s
  · have hb := hscalar (g - j) (p - s + k) (by omega) (by unfold Stable at *; omega) Y hY
    have hCusp : |cuspCorrection P (g - j) (p - s + k) Y| ≤ X := by linarith [abs_nonneg (genusCorrection P (g - j) (p - s + k) Y)]
    have hc : |((2 * j + s - k : ℕ) : ℝ)| ≤ (2 * j + s : ℕ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sub_le (2 * j + s) k
    have hinv := inverse_linear_actual_abs_le_two ((2 * j + s - k : ℕ) : ℝ) (2 * j + s : ℕ) (complexity g p : ℝ) (Nat.cast_nonneg _) hc hh hlin
    rw [actualLargeRatioFactor, ite_eq_left hkr, div_eq_mul_inv, abs_mul]
    exact ((mul_le_mul hCusp hinv (abs_nonneg _) hX.le).trans_eq (by ring)).trans (le_max_right _ _)
  · have hkj : k - (2 * j + s) < j := by omega
    have hb := hscalar (g - (k - (2 * j + s))) (p + 2 * (k - (2 * j + s))) (by omega)
      (by unfold Stable at *; omega) Y hY
    rw [actualLargeRatioFactor, ite_eq_right hkr]
    have hG : |genusCorrection P (g - (k - (2 * j + s))) (p + 2 * (k - (2 * j + s))) Y| ≤ X := by
      linarith [abs_nonneg (cuspCorrection P (g - (k - (2 * j + s))) (p + 2 * (k - (2 * j + s))) Y)]
    exact hG.trans ((by linarith : X ≤ 2 * X).trans (le_max_right _ _))

lemma actual_ratio_factor_previous_single_weight
    (P : PsiTheory) (C B Mc : ℝ) (hC : 1 ≤ C) (hB : 1 ≤ B) (hMc : 0 < Mc)
    (hscalar : ∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i)
    (M A σ₁ a : ℝ) (hA : 0 < A) (hAM : 2 * A ≤ M) (hMcM : Mc * A ≤ M)
    (ha : 0 < a) (haA : a ≤ A) (g p j s L : ℕ) (hj : j ≤ g) (hs : s < p)
    (hstable : Stable (g - j) (p - s)) (hr1 : 1 ≤ 2 * j + s) (hrL : 2 * j + s < L)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hlin : 2 * ((2 * j + s : ℕ) : ℝ) ≤ (complexity g p : ℝ))
    (hLh : (L : ℝ) / (complexity g p : ℝ) ≤ 1)
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hprev : ∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
      ExponentialRemainderStage P M A σ₁ st q (E q)) :
    ∀ k : ℕ, k < (2 * j + s) + j → ∀ m : ℕ, 1 ≤ m → m ≤ L - (2 * j + s) →
      |actualLargeRatioFactor P g p j s Y k -
        truncationValue (formalLargeRatioFactor (formalHierarchyJet P Y) p j s k) m (1 / (complexity g p : ℝ))| ≤
        ((2 + 4 * C) * Real.exp 4) ^ (2 * j + s) * (E m + (4 * B) ^ m) *
          exponentialOrderScale M a p L ^ m / (complexity g p : ℝ) ^ m := by
  intro k hk m hm hmq
  have hem := hE m
  let r := 2 * j + s
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  have hp : 1 ≤ p := by omega
  have hM : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  have hZ : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM ha _ _
  have hh : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by unfold complexity Stable at *; omega)
  have hmL : m < L := by omega
  have hcost := loss_exponential_cost_le_pow (2 + 4 * C) 4 (by linarith) r hr1
  have hknown (p' i : ℕ) (hp' : 1 ≤ p') (hpp : p' ≤ p + r) (hi : i + r ≤ L) :
      |PowerSeries.coeff i (formalCusp P Y p')| + |PowerSeries.coeff i (formalGenus P Y p')| ≤ C * B ^ i * Z ^ i := by
    have hw := known_loss_shifted_scale_le M Mc A a p p' r i L hMc.le ha haA haM hMcM hpp (by omega)
    have ht := (hscalar i p' hp' Y hY).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ (p' : ℝ) + Mc * i) hw i) (by positivity))
    simpa only [formalCusp, formalGenus, PowerSeries.coeff_mk] using ht
  by_cases hkr : k < r
  · have hp' : 1 ≤ p - s + k := by omega
    have hst : Stable (g - j) (p - s + k) := by unfold Stable at *; omega
    have hcomp : (complexity (g - j) (p - s + k) : ℝ) = h - ((r - k : ℕ) : ℝ) := by
      have hn : complexity (g - j) (p - s + k) + (r - k) = complexity g p := by dsimp [r] at *; unfold Stable complexity at *; omega
      have ht : (complexity (g - j) (p - s + k) : ℝ) + ((r - k : ℕ) : ℝ) = h := by dsimp [h]; exact_mod_cast hn
      linarith
    have hc : |((r - k : ℕ) : ℝ)| ≤ (r : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.sub_le r k
    have hf (i : ℕ) (hi : i < m) : |PowerSeries.coeff i (formalCusp P Y (p - s + k))| ≤ C * B ^ i * Z ^ i := by
      have ht := hknown (p - s + k) i hp' (by dsimp [r] at *; omega) (by dsimp [r] at *; omega)
      linarith [abs_nonneg (PowerSeries.coeff i (formalGenus P Y (p - s + k)))]
    have herr := (scalar_lower_order_exponential_bounds P M A σ₁ a ha haA L E hprev (g - j) (p - s + k) m hp' hst (by unfold Stable complexity at *; omega) hm hmL Y hY).1
    have hw := shifted_marking_order_scale_le ha haM (show p - s + k ≤ p + r by omega) (show r + m ≤ L by dsimp [r] at *; omega)
    have herr' : |cuspCorrection P (g - j) (p - s + k) Y - truncationValue (formalCusp P Y (p - s + k)) m (1 / (h - ((r - k : ℕ) : ℝ)))| ≤
        E m * Z ^ m / (h - ((r - k : ℕ) : ℝ)) ^ m := by
      rw [← hcomp]
      exact herr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM ha _ _) hw m) (hE m)) (by positivity))
    have hb := shifted_cusp_inverse_geometric_remainder (cuspCorrection P (g - j) (p - s + k) Y) (E m) C B
      (formalCusp P Y (p - s + k)) m L hm (by dsimp [r] at *; omega) ((r - k : ℕ) : ℝ) r Z h
      (Nat.cast_nonneg _) hc hZ hh hlin hLh (hE m) hC hB hf herr'
    have hcast : ((2 * j + s : ℕ) : ℝ) - k = ((r - k : ℕ) : ℝ) := by dsimp [r]; rw [Nat.cast_sub (by omega)]
    simp only [actualLargeRatioFactor, formalLargeRatioFactor, ite_eq_left (show k < 2 * j + s from hkr), formalHierarchyJet]
    rw [hcast]
    apply hb.trans
    calc
      _ = ((2 + 4 * C) * Real.exp (4 * (r : ℝ))) * (Z ^ m / h ^ m * (E m + (4 * B) ^ m)) := by ring
      _ ≤ ((2 + 4 * C) * Real.exp 4) ^ r * (Z ^ m / h ^ m * (E m + (4 * B) ^ m)) :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = _ := by dsimp [h, Z, r]; ring
  · let b := k - r
    have hb : b < j := by dsimp [b, r] at *; omega
    have hp' : 1 ≤ p + 2 * b := by omega
    have hst : Stable (g - b) (p + 2 * b) := by unfold Stable at *; omega
    have hcomp : complexity (g - b) (p + 2 * b) = complexity g p := by unfold complexity; omega
    have herr := (scalar_lower_order_exponential_bounds P M A σ₁ a ha haA L E hprev (g - b) (p + 2 * b) m hp' hst
      (by unfold Stable complexity at *; omega) hm hmL Y hY).2
    rw [hcomp] at herr
    have hw := shifted_marking_order_scale_le ha haM (show p + 2 * b ≤ p + r by dsimp [r]; omega)
      (show r + m ≤ L by dsimp [r] at *; omega)
    have he : E m ≤ ((2 + 4 * C) * Real.exp 4) ^ r * (E m + (4 * B) ^ m) := by
      have hd : 1 ≤ (2 + 4 * C) * Real.exp 4 := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by norm_num))
      have hdPow : 1 ≤ ((2 + 4 * C) * Real.exp 4) ^ r := one_le_pow₀ hd
      have hf0 : 0 ≤ (4 * B) ^ m := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hdPow) (hE m), mul_nonneg (pow_nonneg (by positivity : 0 ≤ (2 + 4 * C) * Real.exp 4) r) hf0]
    simp only [actualLargeRatioFactor, formalLargeRatioFactor, ite_eq_right (show ¬k < 2 * j + s from hkr), formalHierarchyJet]
    exact herr.trans (div_le_div_of_nonneg_right
      (mul_le_mul he (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM ha _ _) hw m)
        (pow_nonneg (exponentialOrderScale_nonneg hM ha _ _) m) (by positivity)) (by positivity))

#print axioms loss_exponential_cost_le_pow
#print axioms actual_large_ratio_factors_linear_uniform
#print axioms actual_ratio_factor_previous_single_weight
end WP.HigherOrder.V5
