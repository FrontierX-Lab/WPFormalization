import Papers.WP.Proof.Spectral.Huang.Raw.CarrierWeight
import Papers.WP.Proof.Spectral.Huang.Raw.DeficitBookkeeping
import Papers.WP.Proof.Spectral.Huang.Raw.CappedFactorials
import Papers.WP.Proof.Critical.CutGammaConvolution

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

lemma allocation_factorial_sum_le_N {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) : ∑B:p.Block,q.factorialIndex B ≤ ambientFactorialIndex g n := by
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hm : 1 ≤ carrierComplexity h₀ a₀ k := by unfold carrierComplexity; omega
  have he := factorial_budget_N q hg hst
  omega

lemma allocation_factorial_near_ratio {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) (hd : 2*q.deficit ≤ ambientFactorialIndex g n) :
    (∏B:p.Block,((q.factorialIndex B).factorial:ℝ))/
      ((ambientFactorialIndex g n).factorial:ℝ) ≤
        1/(Nat.choose (ambientFactorialIndex g n) q.deficit:ℝ) := by
  have hi := largest_deficit_identity q hg hst
  have hmax (B : p.Block) : q.factorialIndex B ≤ ambientFactorialIndex g n-q.deficit := by
    have hl : q.factorialIndex B ≤ univ.sup q.factorialIndex := le_sup (mem_univ B)
    rw [largestBlock_sup q] at hl
    omega
  have hc := factorial_product_capped univ q.factorialIndex (ambientFactorialIndex g n)
    q.deficit hd (fun B _ => hmax B) (allocation_factorial_sum_le_N q hg hst)
  calc
    _ ≤ (((ambientFactorialIndex g n-q.deficit).factorial:ℝ)*q.deficit.factorial)/
        ((ambientFactorialIndex g n).factorial:ℝ) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_comm (((ambientFactorialIndex g n-q.deficit).factorial:ℝ)),
        WP.Critical.cut_factorial_split_ratio _ _ (by omega),one_div]

lemma allocation_factorial_deep_ratio {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ J : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) (hJ : 2*J ≤ ambientFactorialIndex g n) (hd : J < q.deficit) :
    (∏B:p.Block,((q.factorialIndex B).factorial:ℝ))/
      ((ambientFactorialIndex g n).factorial:ℝ) ≤
        1/(Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  have hi := largest_deficit_identity q hg hst
  have hmax (B : p.Block) : q.factorialIndex B ≤ ambientFactorialIndex g n-J := by
    have hl : q.factorialIndex B ≤ univ.sup q.factorialIndex := le_sup (mem_univ B)
    rw [largestBlock_sup q] at hl
    omega
  have hc := factorial_product_capped univ q.factorialIndex (ambientFactorialIndex g n)
    J hJ (fun B _ => hmax B) (allocation_factorial_sum_le_N q hg hst)
  calc
    _ ≤ (((ambientFactorialIndex g n-J).factorial:ℝ)*J.factorial)/
        ((ambientFactorialIndex g n).factorial:ℝ) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_comm (((ambientFactorialIndex g n-J).factorial:ℝ)),
        WP.Critical.cut_factorial_split_ratio _ _ (by omega),one_div]

/-- The common source pointwise near weight with its exact deficit cusp power. -/
theorem carrier_near_weight_bound (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n h₀ a₀ k : ℕ, 3 ≤ 2*h₀+a₀+k →
      ∀ p : CarrierPattern k, ∀ q : ComplementaryAllocation p g n h₀ a₀,
      2*q.deficit ≤ ambientFactorialIndex g n →
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      q.labeledWeight G ≤ Θ*B^(p.blocks.card+2)*
        ((carrierComplexity h₀ a₀ k-1).factorial:ℝ)*(n+1:ℝ)^(q.deficit+1)/
          (Nat.choose (ambientFactorialIndex g n) q.deficit:ℝ) := by
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := carrier_labeled_weight_bound P G
  refine ⟨B,κ,hB,hκ,g₀,hg₀,?_⟩
  intro g hg n h₀ a₀ k hst p q hd Θ hΘ hΘinv
  have hraw := h g hg n h₀ a₀ k hst p q Θ hΘ hΘinv
  have hl := carrier_multinomial_near q (hg₀.trans hg) hst
  have hf := allocation_factorial_near_ratio q (hg₀.trans hg) hst hd
  calc
    _ ≤ _ := hraw
    _ = (Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ))*
        ((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏C:p.Block,(q.cusps C).factorial))*
        ((∏C:p.Block,((q.factorialIndex C).factorial:ℝ))/
          ((ambientFactorialIndex g n).factorial:ℝ)) := by simp only [Nat.cast_prod]; ring
    _ ≤ _ := by
      have hA : 0 ≤ Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ) := by positivity
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hl hA) hf (by positivity) (by positivity)
      convert hh using 1; ring

end WP.V5.Spectral.RawFollowup
