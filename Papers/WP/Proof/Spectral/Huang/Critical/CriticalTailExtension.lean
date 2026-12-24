import Papers.WP.Proof.Spectral.Huang.Critical.CriticalSeparatingTail

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral
open WP.External Real Filter

lemma exists_critical_exponent (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ θ < 1 / (512 * M ^ 2) := by
  obtain ⟨θ, hθ, hsmall⟩ := exists_between
    (show (0 : ℝ) < min (1 / 4) (1 / (512 * M ^ 2)) by positivity)
  exact ⟨θ, hθ, (lt_min_iff.mp hsmall).1, (lt_min_iff.mp hsmall).2⟩

lemma graded_constant_mono {C K t : ℕ} (hC : 1 ≤ C) (hCK : C ≤ K) (ht : 1 ≤ t) :
    ((C * t : ℕ) : ℝ) ^ (C * t) ≤ ((K * t : ℕ) : ℝ) ^ (K * t) := by
  have hb : (1 : ℝ) ≤ (K * t : ℕ) := by exact_mod_cast (show 1 ≤ K * t by nlinarith)
  calc
    _ ≤ ((K * t : ℕ) : ℝ) ^ (C * t) := by gcongr
    _ ≤ _ := pow_le_pow_right₀ hb (Nat.mul_le_mul_right t hCK)

/-- v5 Appendix H, both actual complementary-volume tail replacements, with
one common exponent and constant.  No spectral conclusion or retained-record
expansion is assumed.  The full H orbital and polynomial outputs are downstream. -/
theorem critical_tail_extension {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 13 ≤ K ∧
      ∀ᶠ g : ℕ in atTop,
        (∀ n h₀ a₀ k R : ℕ, 1 ≤ k → 3 ≤ 2 * h₀ + a₀ + k →
          (n + 1 : ℝ) ≤ M * sqrt g →
          (carrierOrder h₀ a₀ k R : ℝ) ≤ (g : ℝ) ^ θ →
          ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
          complementaryBoundaryTail G g n h₀ a₀ k R x ≤
            (((K * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (K * carrierOrder h₀ a₀ k R) /
              (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2)) *
                (1 + ∑ i, x i) ^ k * exp (∑ i, x i)) ∧
        (∀ n r : ℕ, 1 ≤ r → (n + 1 : ℝ) ≤ M * sqrt g →
          (r : ℝ) ≤ (g : ℝ) ^ θ → ∀ x : ℝ, 0 ≤ x →
          orderedSeparatingTail G g n r x ≤
            ((K * r : ℕ) : ℝ) ^ (K * r) / (g : ℝ) ^ r *
              (n + 1 : ℝ) ^ (r + 1) * exp x) := by
  obtain ⟨θ, hθ, hquarter, hsmall⟩ := exists_critical_exponent M hM
  obtain ⟨K₁, hK₁, hc⟩ := critical_complementary_boundary_tail G M θ hM hθ hquarter hsmall
  obtain ⟨K₂, hK₂, hs⟩ := critical_ordered_separating_tail G M θ hM hθ hquarter hsmall
  let K := max K₁ K₂
  refine ⟨θ, hθ, K, hK₁.trans (le_max_left _ _), ?_⟩
  filter_upwards [hc, hs] with g hcg hsg
  constructor
  · intro n h₀ a₀ k R hk hstable hn ht x hx
    apply (hcg n h₀ a₀ k R hk hstable hn ht x hx).trans
    have hΛ : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
    gcongr
    exact graded_constant_mono (by omega) (le_max_left K₁ K₂)
      (by unfold carrierOrder; omega)
  · intro n r hr hn hrg x hx
    apply (hsg n r hr hn hrg x hx).trans
    gcongr
    exact graded_constant_mono (by omega) (le_max_right K₁ K₂) hr

end WP.V5.Spectral
