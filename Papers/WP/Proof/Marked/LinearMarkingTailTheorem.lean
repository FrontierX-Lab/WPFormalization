import Papers.WP.Proof.Marked.LinearGenusFirstOrder
import Papers.WP.Proof.Statements.TopologyTails

/-! The complete v5 Lemma linear-tails with ONE simultaneous choice of
eta, order fraction, envelope/tail/first-order constant, and loss base.
All quantities are the original W, S/T tails, profile and corrections. -/
noncomputable section
namespace WP
open Set

/-- Complete linear marking and order ranges, including the all-marking
envelope, both original smaller-loss tails and every first-order clause. -/
theorem linear_marking_and_order_ranges (P : PsiTheory) :
    ∃ η c C B : ℝ, 0 < η ∧ η < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < C ∧ 0 < B ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        W P g p Y ≤ C * Real.Gamma (complexity g p : ℝ) *
          (A Y)⁻¹ ^ complexity g p / Real.sqrt (complexity g p : ℝ)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 2 ≤ L → (L : ℝ) ≤ c * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀, separatingSTail P g p L Y ≤
          C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L) ∧
      (∀ g p : ℕ, 2 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ c * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀, separatingTTail P g p L Y ≤
          C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCorrection P g p Y - 1| + |genusCorrection P g p Y - 1| ≤
          C * ((p : ℝ) + 1) / (complexity g p : ℝ) ∧
        ∀ d : List ℕ, d.length = p → 0 ≤ 1 - profile P g d Y ∧
          1 - profile P g d Y ≤ min 1
            (C * (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ))) := by
  obtain ⟨Ce, hCe, hEnvelope⟩ := W_all_marking_gamma_envelope P
  obtain ⟨ηt, c, Ct, B, hηt, hηt1, hc, hc1, hCt, hB, hS, hT⟩ :=
    topology_tails_linear P
  obtain ⟨ηf, Cf, hηf, hηf1, hCf, hFirst⟩ := linear_marking_first_order P
  let η := min ηt ηf
  let C := Ce + Ct + Cf
  have hη : 0 < η := by dsimp [η]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCeC : Ce ≤ C := by dsimp [C]; linarith
  have hCtC : Ct ≤ C := by dsimp [C]; linarith
  have hCfC : Cf ≤ C := by dsimp [C]; linarith
  have hηt' : η ≤ ηt := min_le_left _ _
  have hηf' : η ≤ ηf := min_le_right _ _
  refine ⟨η, c, C, B, hη, hηt'.trans_lt hηt1, hc, hc1, hC, hB, ?_, ?_, ?_, ?_⟩
  · intro g p hp hs Y hY
    apply (hEnvelope g p hp hs Y hY).trans
    have he := mul_le_mul_of_nonneg_right hCeC
      (WGammaScale_pos (complexity g p)
        (by unfold Stable complexity at *; omega) Y hY).le
    simpa only [WGammaScale, mul_div_assoc, mul_assoc] using he
  · intro g p hp hs hpη L hL hLc Y hY
    have hpt := hpη.trans (mul_le_mul_of_nonneg_right hηt' (Nat.cast_nonneg _))
    exact (hS g p hp hs hpt L hL hLc Y hY).trans
      (mul_le_mul_of_nonneg_right hCtC (by positivity))
  · intro g p hp hs hpη L hL hLc Y hY
    have hpt := hpη.trans (mul_le_mul_of_nonneg_right hηt' (Nat.cast_nonneg _))
    exact (hT g p hp hs hpt L hL hLc Y hY).trans
      (mul_le_mul_of_nonneg_right hCtC (by positivity))
  · intro g p hp hs hpη Y hY
    have hpf := hpη.trans (mul_le_mul_of_nonneg_right hηf' (Nat.cast_nonneg _))
    have he := hFirst g p hp hs hpf Y hY
    constructor
    · apply he.2.trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right hCfC (by positivity)
    · intro d hd
      have hb := he.1 d hd
      refine ⟨hb.1, hb.2.trans ?_⟩
      apply min_le_min le_rfl
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCfC (by positivity)) (by positivity)
end WP
