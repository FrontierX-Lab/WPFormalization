import Papers.WP.Proof.Spectral.Huang.Critical.CriticalComplementaryTail
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset

theorem critical_complementary_boundary_tail {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∃ K : ℕ, 13 ≤ K ∧
      ∀ᶠ g : ℕ in Filter.atTop, ∀ n h₀ a₀ k R : ℕ, 1 ≤ k →
        3 ≤ 2 * h₀ + a₀ + k → (n + 1 : ℝ) ≤ M * sqrt g →
        (carrierOrder h₀ a₀ k R : ℝ) ≤ (g : ℝ) ^ θ →
        ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
        complementaryBoundaryTail G g n h₀ a₀ k R x ≤
          (((K * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (K * carrierOrder h₀ a₀ k R) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2)) *
              (1 + ∑ i, x i) ^ k * exp (∑ i, x i) := by
  obtain ⟨K, hK, hevent⟩ := critical_complementary_volume_tail G M θ hM hθ hquarter hsmall
  refine ⟨K, hK, ?_⟩
  filter_upwards [hevent] with g hg
  intro n h₀ a₀ k R hk hs hn ht x hx
  have hΛ : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
  calc
    _ ≤ ((1 + ∑ i, x i) ^ k * exp (∑ i, x i)) *
        complementaryVolumeTail G g n h₀ a₀ k R :=
      complementaryBoundaryTail_upper G g n h₀ a₀ k R x hk hs hx
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (hg n h₀ a₀ k R hk hs hn ht)
        (by positivity : 0 ≤ (1 + ∑ i, x i) ^ k * exp (∑ i, x i))
      convert hh using 1
      ring

end WP.V5.Spectral
