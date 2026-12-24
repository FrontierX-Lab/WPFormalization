import Papers.WP.Proof.Spectral.Huang.Raw.AllocationCount

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

/-- The full actual deep sum, before only the elementary 3t prefactor compression. -/
theorem pattern_deep_factorial_bound (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n h₀ a₀ k R J : ℕ, 3 ≤ 2*h₀+a₀+k →
      2*J ≤ ambientFactorialIndex g n →
      ∀ p : CarrierPattern k, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      patternDeepTail G p g n h₀ a₀ R J ≤
        Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ)*
          (p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)/
            (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  classical
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := carrier_labeled_weight_bound P G
  refine ⟨B,κ,hB,hκ,max 3 g₀,by omega,?_⟩
  intro g hg n h₀ a₀ k R J hst hJ p Θ hΘ hΘinv
  let A : ℝ := Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ)
  let T : ℝ := A*(p.blocks.card+1:ℝ)^n/(Nat.choose (ambientFactorialIndex g n) J:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpoint (q : ComplementaryAllocation p g n h₀ a₀) (hq : J < q.deficit) :
      q.labeledWeight G ≤ T := by
    have hraw := h g (by omega) n h₀ a₀ k hst p q Θ hΘ hΘinv
    have hl := carrier_multinomial_deep q
    have hf := allocation_factorial_deep_ratio q (by omega) hst hJ hq
    calc
      _ ≤ _ := hraw
      _ = A*((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏C:p.Block,(q.cusps C).factorial))*
          ((∏C:p.Block,((q.factorialIndex C).factorial:ℝ))/
            ((ambientFactorialIndex g n).factorial:ℝ)) := by
        simp only [Nat.cast_prod]
        dsimp [A]
        ring
      _ ≤ T := by
        have hh := mul_le_mul (mul_le_mul_of_nonneg_left hl hA) hf (by positivity) (by positivity)
        convert hh using 1; dsimp [T]; ring
  have hc := complementary_allocation_count p g n h₀ a₀ (by omega) hst
  have hcr : (Fintype.card (ComplementaryAllocation p g n h₀ a₀):ℝ) ≤
      (ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card) := by exact_mod_cast hc
  unfold patternDeepTail
  calc
    _ ≤ ∑_q : ComplementaryAllocation p g n h₀ a₀,T := by
      apply sum_le_sum
      intro q _
      split_ifs with hq
      · exact hpoint q hq.2
      · exact hT
    _ = (Fintype.card (ComplementaryAllocation p g n h₀ a₀):ℝ)*T := by simp
    _ ≤ (ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)*T :=
      mul_le_mul_of_nonneg_right hcr hT
    _ = _ := by dsimp [T,A]; ring

end WP.V5.Spectral.RawFollowup
