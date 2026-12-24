import Papers.WP.Proof.HigherOrder.V5ActualKdVLowRow

/-! The actual KdV omitted topology is bounded by the accepted linear D8
producer. The region is linear in Z/h, and the estimate is a conclusion. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_kdv_tail_linear_forcing (P : PsiTheory) (A : ℝ) :
    ∃ C B δ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ M : ℝ, 2 ≤ M → 2 * A ≤ M → ∀ a : ℝ, 0 < a → a ≤ A →
      ∀ g p L : ℕ, 2 ≤ p → Stable g p → 1 ≤ complexity g p → 2 ≤ L →
      exponentialOrderScale M a p L / (complexity g p : ℝ) < δ₀ → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |markedSplitLossTail P g p 2 L Y| ≤
        C * B ^ L * exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L := by
  obtain ⟨η, c, C, B, hη, _hη1, hc, _hc1, hC, hB, _henv, _hS, hT, _hfirst⟩ := linear_marking_and_order_ranges P
  let δ₀ := min (1 / 2) (min η c)
  have hδη : δ₀ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ₀ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, B, δ₀, hC, hB, by dsimp [δ₀]; positivity, min_le_left _ _, ?_⟩
  intro M _hM hAM a ha haA g p L hp hs hh hL hsmall Y hY
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by omega)
  have hZp : (p : ℝ) + 2 * L ≤ Z := by
    have hb : 2 * (L : ℝ) ≤ M * L / a := (le_div_iff₀ ha).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (show 2 * a ≤ M by linarith) (Nat.cast_nonneg (α := ℝ) L)])
    dsimp [Z, exponentialOrderScale]
    linarith
  have hZh : Z < δ₀ * h := by
    have ht := (div_lt_iff₀ hh0).mp hsmall
    exact ht
  have hpη : (p : ℝ) ≤ η * h := by
    have he := mul_le_mul_of_nonneg_right hδη hh0.le
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hLc : (L : ℝ) ≤ c * h := by
    have he := mul_le_mul_of_nonneg_right hδc hh0.le
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) L]
  have htail := hT g p hp hs hpη L (by omega) hLc Y hY
  have hg := linear_weight_parent_genus_large g p L M A a hAM ha haA hh (hsmall.trans_le (min_le_left _ _))
  have hn : 0 ≤ markedSplitLossTail P g p 2 L Y := Finset.sum_nonneg
    (fun j _ => markedSplitLossTailGenus_nonneg P g p 2 L j (by omega) hp (Or.inr rfl) Y hY)
  rw [abs_of_nonneg hn]
  have hbase : B * ((p : ℝ) + L) / h ≤ B * Z / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) L]) hB.le) hh0.le
  exact htail.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase L) hC.le).trans_eq (by rw [div_pow, mul_pow]; ring))

#print axioms actual_kdv_tail_linear_forcing
end WP.HigherOrder.V5
