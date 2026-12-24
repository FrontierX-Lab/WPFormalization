import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingRawComplete
noncomputable section
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset
theorem huang_classical_separating_raw {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ g n r J : ℕ, ∀ Θ : ℝ, 3 ≤ g → 1 ≤ r →
        RawTailDomain g n 1 (r - 1) J → 1 ≤ Θ →
        Θ⁻¹ ≤ exp (-κ * (n : ℝ) * (n + 1 : ℝ) / (2 * g)) →
        separatingNearTail G g n r J ≤
          12 * B * Θ * (r.factorial : ℝ) / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1) ∧
        separatingDeepTail G g n r J ≤
          B * Θ * (g + 1 : ℝ) * 2 ^ n / (Nat.choose (ambientFactorialIndex g n) J : ℝ) ∧
        exp ((ambientFactorialIndex g n : ℝ) * log (64 * (n + 1 : ℝ)) /
          (128 * (n + 1 : ℝ))) ≤ (Nat.choose (ambientFactorialIndex g n) J : ℝ) ∧
        (r : ℝ) * log g + log (g + 1 : ℝ) + (n : ℝ) * log 2 ≤
          criticalDeepExponent g (n + 1) r := RawFollowup.huang_separating_raw_proved G

end WP.V5.Spectral
