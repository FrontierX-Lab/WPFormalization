import Papers.WP.Proof.Spectral.Huang.Raw.CarrierRawComplete
import Papers.WP.Proof.Spectral.Huang.Classical.PatternCountClassical
noncomputable section
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset

theorem huang_classical_pattern_count (k t:ℕ)(ht:2 ≤ t)(hk:k ≤ t+1) :
    Fintype.card (CarrierPattern k) ≤ (4*t)^(4*t) := by
  have hb:k+1 ≤ 4*t:=by omega
  have he:2*k ≤ 4*t:=by omega
  exact (RetainedProof.classical_carrier_pattern_count k).trans (by
    calc
      _ ≤ (4*t)^(2*k):=Nat.pow_le_pow_left hb _
      _ ≤ _:=Nat.pow_le_pow_right (by omega) he)

theorem huang_classical_raw_tail_bounds {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℕ, 4 ≤ C ∧
      ∀ (g n h₀ a₀ k R J : ℕ) (Θ : ℝ), 3 ≤ g → 1 ≤ k →
        3 ≤ 2 * h₀ + a₀ + k →
        RawTailDomain g n (carrierComplexity h₀ a₀ k) R J →
        1 ≤ Θ → Θ⁻¹ ≤ exp (-κ * (n : ℝ) * (n + 1 : ℝ) / (2 * g)) →
        let t := carrierOrder h₀ a₀ k R
        let N := ambientFactorialIndex g n
        (exp ((N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ≤
          (Nat.choose N J : ℝ)) ∧
        ∀ p : CarrierPattern k,
          patternNearTail G p g n h₀ a₀ R J ≤
            Θ * ((C * t : ℕ) : ℝ) ^ (8 * t) /
              (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) ∧
          patternDeepTail G p g n h₀ a₀ R J ≤
            Θ * ((C * t : ℕ) : ℝ) ^ (3 * t) *
              (p.blocks.card + 1 : ℝ) ^ n * (N + 1 : ℝ) ^ (2 * p.blocks.card) /
                (Nat.choose N J : ℝ) ∧
          (R + 1 : ℝ) * log g + (n : ℝ) * log (p.blocks.card + 1 : ℝ) +
            2 * (p.blocks.card : ℝ) * log (N + 1 : ℝ) ≤
              criticalDeepExponent g (n + 1) t := RawFollowup.huang_raw_tail_bounds_proved G

end WP.V5.Spectral
