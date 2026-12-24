import Papers.WP.Proof.HigherOrder.V5ActualSeparatingFullSource

/-! The actual loss-r large-component ratio times its actual large profile, including KdV loss one.
Every finite product term contains one strict lower-order error. Known
scalar prefixes are jointly estimated; the actual profile suffix uses its
proved bound <=1. This is not an assumed compound remainder interface. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_large_component_profile_single_weight_loss_one
    (P : PsiTheory) (C B Mc σ₀ : ℝ) (hC : 1 ≤ C) (hB : 1 ≤ B) (hMc : 0 < Mc) (hσ₀ : 0 < σ₀)
    (hprof : ∀ i : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profileCoefficient P Y d i| ≤ C * B ^ i * (d.length + Mc * i) ^ i * Real.exp (σ₀ * d.sum))
    (hscalar : ∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i) :
    ∃ K : ℝ, 0 < K ∧ ∀ M A σ₁ a : ℝ, 0 < A → 2 * A ≤ M → Mc * A ≤ M → σ₀ ≤ σ₁ →
      0 < a → a ≤ A → ∀ g p j s L : ℕ, j ≤ g → s < p → Stable (g - j) (p - s) →
      1 ≤ 2 * j + s → 2 * j + s < L → ∀ d : List ℕ, d.length = p - s →
      ∀ Y ∈ Icc (0 : ℝ) y₀, 2 * ((2 * j + s : ℕ) : ℝ) ≤ (complexity g p : ℝ) →
      (L : ℝ) / (complexity g p : ℝ) ≤ 1 → ∀ E : ℕ → ℝ, (∀ m, 0 ≤ E m) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st q (E q)) →
      |(W P (g - j) (p - s) Y / W P g p Y) * profile P (g - j) d Y -
        truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s *
          complexityShift ((2 * j + s : ℕ) : ℝ) (formalProfile P Y d)) L (1 / (complexity g p : ℝ))| ≤
        K ^ (2 * j + s) * exponentialOrderScale M a p L ^ (L - (2 * j + s)) /
          (complexity g p : ℝ) ^ L * Real.exp ((σ₁ + a) * d.sum) *
          ((∑ i ∈ Finset.range (L - (2 * j + s)), (8 * B) ^ i * E (L - (2 * j + s) - i)) + (8 * B) ^ (L - (2 * j + s))) := by
  obtain ⟨V, hV, hfactor⟩ := actual_large_ratio_factors_linear_uniform P
  obtain ⟨_K, A₀, _hρ, _hK, hA₀, _hweight, hAb⟩ := selected_actual_kernel_geometric_bounds
  let Dp := Real.exp 1 * (2 * C) ^ 3
  let De := (2 + 4 * C) * Real.exp 4
  let K₀ := 3 * Dp * De * V ^ 2
  have hDp : 0 < Dp := by dsimp [Dp]; positivity
  have hDe : 1 ≤ De := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by norm_num))
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨A₀ * K₀, mul_pos hA₀ hK₀, ?_⟩
  intro M A σ₁ a hA hAM hMcM hσσ ha haA g p j s L hj hs hstable hrpos hrL d hd Y hY hlin hLh E hE hprev
  let r := 2 * j + s
  let q := L - r
  let n := r + j
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  let ED := Real.exp ((σ₁ + a) * d.sum)
  let F := formalHierarchyJet P Y
  let fs := formalRatioProfileFactor F p j s (complexityShift (r : ℝ) (formalProfile P Y d))
  let xs := actualRatioProfileFactor P g p j s Y (profile P (g - j) d Y)
  have hM : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  have hZ : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM ha _ _
  have hh : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by unfold complexity Stable at *; omega)
  have hq : 1 ≤ q := by dsimp [q, r]; omega
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hnr : n + 1 ≤ 2 * r := by dsimp [n, r]; omega
  have hED : 1 ≤ ED := Real.one_le_exp (by
    have hσ₁ : 0 < σ₁ := hσ₀.trans_le hσσ
    positivity)
  have hED0 : 0 ≤ ED := by linarith
  have hEDp : 0 < ED := Real.exp_pos _
  have hd1 : 1 ≤ d.length := by omega
  have hX : ∀ k : ℕ, k < n + 1 → |xs k| ≤ V := by
    intro k hk
    by_cases hkn : k < n
    · simpa only [xs, actualRatioProfileFactor, n, r, ite_eq_left hkn] using hfactor g p j s hj hs hstable Y hY hlin k hkn
    · have hpr := (profile_monotone P (g - j) d (by simpa only [hd] using hstable) 0 (by omega) Y hY).2
      have habs : |profile P (g - j) d Y| ≤ 1 := by simpa only [abs_of_nonneg hpr.1] using hpr.2
      simpa only [xs, actualRatioProfileFactor, n, r, ite_eq_right hkn] using habs.trans hV
  have hknown (p' i : ℕ) (hp' : 1 ≤ p') (hpp : p' ≤ p + r) (hi : i + r ≤ L) :
      |PowerSeries.coeff i (formalCusp P Y p')| + |PowerSeries.coeff i (formalGenus P Y p')| ≤ C * B ^ i * Z ^ i := by
    have hw := known_loss_shifted_scale_le M Mc A a p p' r i L hMc.le ha haA haM hMcM hpp (by omega)
    have ht := (hscalar i p' hp' Y hY).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ (p' : ℝ) + Mc * i) hw i) (by positivity))
    simpa only [formalCusp, formalGenus, PowerSeries.coeff_mk] using ht
  have hcoeff : ∀ k : ℕ, k < n + 1 → ∀ i : ℕ, i < q →
      |PowerSeries.coeff i (∏ b ∈ Finset.range k, fs b)| ≤ Dp ^ r * (4 * B) ^ i * Z ^ i := by
    intro k hk i hi
    have heq : (∏ b ∈ Finset.range k, fs b) = ∏ b ∈ Finset.range k, formalLargeRatioFactor F p j s b := by
      apply Finset.prod_congr rfl
      intro b hb
      exact ite_eq_left (by have hb' := Finset.mem_range.mp hb; dsimp [n, r] at *; omega)
    rw [heq]
    have hb := formal_large_ratio_prefix_geometric F p j s k i L C B Z hr1 (by dsimp [n, r] at *; omega)
      (by dsimp [q, r] at *; omega) hC hB hZ
      (by
        intro b hb v hv
        have ht := hknown (p - s + b) v (by omega) (by dsimp [r] at *; omega) (by dsimp [q, r] at *; omega)
        change |PowerSeries.coeff v (formalCusp P Y (p - s + b))| ≤ _
        linarith [abs_nonneg (PowerSeries.coeff v (formalGenus P Y (p - s + b)))])
      (by
        intro b hb v hv
        have ht := hknown (p + 2 * b) v (by omega) (by dsimp [r] at *; omega) (by dsimp [q, r] at *; omega)
        change |PowerSeries.coeff v (formalGenus P Y (p + 2 * b))| ≤ _
        linarith [abs_nonneg (PowerSeries.coeff v (formalCusp P Y (p + 2 * b)))])
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * B) (by linarith : 2 * B ≤ 4 * B) i
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (pow_nonneg hZ0 i))
  have herr : ∀ k : ℕ, k < n + 1 → ∀ m : ℕ, 1 ≤ m → m ≤ q →
      |xs k - truncationValue (fs k) m (1 / h)| ≤ De ^ r * (E m + (4 * B) ^ m) * ED * Z ^ m / h ^ m := by
    intro k hk m hm hmq
    have hmL : m < L := by dsimp [q, r] at *; omega
    by_cases hkn : k < n
    · have hb := actual_ratio_factor_previous_single_weight P C B Mc hC hB hMc hscalar M A σ₁ a hA hAM hMcM ha haA
        g p j s L hj hs hstable hr1 hrL Y hY hlin hLh E hE hprev k hkn m hm hmq
      have ht := mul_le_mul_of_nonneg_left hED (show 0 ≤ De ^ r * (E m + (4 * B) ^ m) * Z ^ m / h ^ m by
        have hem := hE m
        positivity)
      simp only [mul_one] at ht
      change |(if k < n then actualLargeRatioFactor P g p j s Y k else profile P (g - j) d Y) -
        truncationValue (if k < n then formalLargeRatioFactor F p j s k else complexityShift (r : ℝ) (formalProfile P Y d)) m (1 / h)| ≤ _
      rw [ite_eq_left hkn, ite_eq_left hkn]
      simpa only [F, De, Z, h, mul_one, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using hb.trans ht
    · have hcomp : (complexity (g - j) (p - s) : ℝ) = h - (r : ℝ) := by
        have hn : complexity (g - j) (p - s) + r = complexity g p := by dsimp [r]; unfold Stable complexity at *; omega
        have ht : (complexity (g - j) (p - s) : ℝ) + (r : ℝ) = h := by dsimp [h]; exact_mod_cast hn
        linarith
      have hx := hprev m hm hmL 0
      change ExponentialProfileRemainderBound P M A σ₁ m (E m) at hx
      have ht := hx a ha haA (g - j) d hd1 (by simpa only [hd] using hstable)
        (by rw [hd]; unfold Stable complexity at *; omega) Y hY
      have hw := exponentialOrderScale_mono hM ha (Nat.sub_le p s) (show m ≤ L by omega)
      rw [hd, hcomp] at ht
      have hx' : |profile P (g - j) d Y - truncationValue (formalProfile P Y d) m (1 / (h - (r : ℝ)))| ≤ E m * ED * Z ^ m / (h - (r : ℝ)) ^ m := by
        have hden : 0 < h - (r : ℝ) := by rw [← hcomp]; exact_mod_cast (show 0 < complexity (g - j) (p - s) by unfold Stable complexity at *; omega)
        have hpow := pow_le_pow_left₀ (exponentialOrderScale_nonneg hM ha _ _) hw m
        exact ht.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (hE m)) (pow_nonneg hden.le m)) hED0).trans_eq (by ring))
      have hf (i : ℕ) (hi : i < m) : |PowerSeries.coeff i (formalProfile P Y d)| ≤ C * B ^ i * Z ^ i * ED := by
        have hw := known_loss_shifted_scale_le M Mc A a p d.length r i L hMc.le ha haA haM hMcM (by rw [hd]; omega) (by dsimp [q, r] at *; omega)
        have hb := hprof i d hd1 Y hY
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (d.length : ℝ) + Mc * i) hw i
        have hexp : Real.exp (σ₀ * d.sum) ≤ ED := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : σ₀ ≤ σ₁ + a) (Nat.cast_nonneg _))
        simpa only [formalProfile, PowerSeries.coeff_mk] using hb.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hexp (Real.exp_pos _).le (by positivity))
      have hb := shifted_profile_geometric_remainder (profile P (g - j) d Y) (E m) ED C B (formalProfile P Y d) m L (by omega)
        r r Z h (Nat.cast_nonneg _) (by rw [abs_of_nonneg (Nat.cast_nonneg _)]) hZ hh hlin hLh (hE m) hED0 hC hB hf hx'
      have hcost : (1 + C) * Real.exp (3 * (r : ℝ)) ≤ De ^ r := by
        have he := Real.exp_le_exp.mpr (show 3 * (r : ℝ) ≤ 4 * r by nlinarith [Nat.cast_nonneg (α := ℝ) r])
        have hc := loss_exponential_cost_le_pow (2 + 4 * C) 4 (by linarith) r hr1
        exact (mul_le_mul (by linarith : 1 + C ≤ 2 + 4 * C) he (Real.exp_pos _).le (by positivity)).trans hc
      have hforce : E m + (2 * B) ^ m ≤ E m + (4 * B) ^ m :=
        add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (by linarith : 2 * B ≤ 4 * B) m)
      have hcost2 := mul_le_mul hcost hforce (by have hem := hE m; positivity) (by positivity : 0 ≤ De ^ r)
      have hfinal := mul_le_mul_of_nonneg_right hcost2 (show 0 ≤ Z ^ m / h ^ m * ED by positivity)
      simp only [xs, fs, actualRatioProfileFactor, formalRatioProfileFactor, n, r, ite_eq_right hkn]
      apply hb.trans
      calc
        _ = ((1 + C) * Real.exp (3 * (r : ℝ)) * (E m + (2 * B) ^ m)) * (Z ^ m / h ^ m * ED) := by ring
        _ ≤ De ^ r * (E m + (4 * B) ^ m) * (Z ^ m / h ^ m * ED) := hfinal
        _ = _ := by ring
  have hb := finite_product_single_weight_geometric_uniform xs fs (n + 1) q r hq hnr Z h V Dp De (4 * B) ED
    hZ0 hh hV hDp.le (by linarith) (by positivity) hED0 E hE hX hcoeff herr
  dsimp only [xs, fs, n, r] at hb
  rw [actualRatioProfileFactor_product, formalRatioProfileFactor_product] at hb
  have hpref := large_component_product_remainder_pairing P g p j s L F
    (complexityShift (r : ℝ) (formalProfile P Y d)) (profile P (g - j) d Y) hrL.le Y hY hj hs hstable
  rw [hpref]
  have hAcoef := pow_le_pow_left₀ (abs_nonneg (WP.A Y)) (hAb Y hY) r
  have hpre : |WP.A Y| ^ r / h ^ r ≤ A₀ ^ r / h ^ r := div_le_div_of_nonneg_right hAcoef (pow_nonneg hh.le r)
  have hrem0 : 0 ≤ K₀ ^ r * Z ^ q / h ^ q * ED * ((∑ i ∈ Finset.range q, (8 * B) ^ i * E (q - i)) + (8 * B) ^ q) := by
    have hs0 : 0 ≤ ∑ i ∈ Finset.range q, (8 * B) ^ i * E (q - i) := Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _))
    positivity
  have hbound := mul_le_mul hpre hb (abs_nonneg _) (by positivity : 0 ≤ A₀ ^ r / h ^ r)
  have hpow : h ^ r * h ^ q = h ^ L := by rw [← pow_add]; congr 1; dsimp [q, r]; omega
  apply hbound.trans_eq
  rw [show 2 * (4 * B) = 8 * B by ring]
  change A₀ ^ r / h ^ r * (K₀ ^ r * Z ^ q / h ^ q * ED *
      ((∑ i ∈ Finset.range q, (8 * B) ^ i * E (q - i)) + (8 * B) ^ q)) =
    (A₀ * K₀) ^ r * Z ^ q / h ^ L * ED *
      ((∑ i ∈ Finset.range q, (8 * B) ^ i * E (q - i)) + (8 * B) ^ q)
  rw [mul_pow, ← hpow]
  dsimp only [K₀]
  ring

#print axioms actual_large_component_profile_single_weight_loss_one
end WP.HigherOrder.V5
