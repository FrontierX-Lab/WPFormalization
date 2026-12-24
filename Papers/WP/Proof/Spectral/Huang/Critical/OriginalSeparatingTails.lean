import Papers.WP.Proof.Spectral.Huang.Critical.CriticalSeparatingTail

/-! Original (J.36) with the exact near and deep separating sectors. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral

open WP WP.External Real Filter

set_option maxHeartbeats 0 in
-- The original separating tails combine all three bounds with their explicit prefactors.
/-- The same ordered WP kernel has both unabsorbed sector bounds and the
original final growing-boundary estimate, including `r = 1`. -/
theorem original_critical_separating_tails_J36 {P : PsiTheory} (G : WeilPeterssonGeometry P)
    (M θ : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ) (hquarter : θ < 1 / 4)
    (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∃ B κ : ℝ, 1 ≤ B ∧ 0 < κ ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ n r : ℕ, 1 ≤ r → (n + 1 : ℝ) ≤ M * sqrt g →
        (r : ℝ) ≤ (g : ℝ) ^ θ →
        let N := ambientFactorialIndex g n
        let J := ⌊(N : ℝ) / (64 * (n + 1 : ℝ))⌋₊
        let A := B * exp (κ * M ^ 2 / 2)
        separatingNearTail G g n r J ≤
          12 * A * (r.factorial : ℝ) / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1) ∧
        separatingDeepTail G g n r J ≤
          A * (g + 1 : ℝ) * 2 ^ n * exp (-(N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ∧
        ∀ x : ℝ, 0 ≤ x → orderedSeparatingTail G g n r x ≤
          ((K * r : ℕ) : ℝ) ^ (K * r) / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1) * exp x := by
  have hM' : 0 < M := by linarith
  obtain ⟨κ, hκ, B, hB, hRaw⟩ := huang_classical_separating_raw G
  obtain ⟨K, hK, hFinal⟩ := critical_ordered_separating_tail G M θ hM' hθ hquarter hsmall
  refine ⟨B, κ, hB, hκ, K, hK, ?_⟩
  filter_upwards [hFinal, critical_linear_domain_nat (2 * M) θ (by positivity) (by linarith),
    eventually_ge_atTop (3 : ℕ)] with g hF hL hg
  intro n r hr hn hrg
  let N := ambientFactorialIndex g n
  let J := ⌊(N : ℝ) / (64 * (n + 1 : ℝ))⌋₊
  let Θ := exp (κ * M ^ 2 / 2)
  have hlinear : 128 * ((r - 1) + 1 + 1) * (n + 1) ≤ g := by
    calc
      _ ≤ 128 * (2 * r) * (n + 1) := by gcongr; omega
      _ = 128 * r * ((2 * n + 1) + 1) := by ring
      _ ≤ g := hL (2 * n + 1) r (by push_cast; linarith) hrg
  have hd := rawTailDomain_of_linear g n 1 (r - 1) hg (by omega) hlinear
  have hnorm := critical_volume_normalization κ M hκ hM' (by omega : 0 < g) hn
  obtain ⟨hnear, hdeep, hchoose, _⟩ := hRaw g n r J Θ hg hr hd hnorm.1 hnorm.2
  refine ⟨by simpa only [mul_assoc] using hnear, ?_, hF n r hr hn hrg⟩
  change separatingDeepTail G g n r J ≤ B * Θ * (g + 1 : ℝ) * 2 ^ n * _
  calc
    _ ≤ _ := hdeep
    _ ≤ (B * Θ * (g + 1 : ℝ) * 2 ^ n) /
        exp ((N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (exp_pos _) hchoose
    _ = _ := by
      rw [show -(N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)) =
        -((N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) by ring, exp_neg, div_eq_mul_inv]

end WP.V5.Spectral
