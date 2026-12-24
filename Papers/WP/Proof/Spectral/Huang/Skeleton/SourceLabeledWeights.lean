import Papers.WP.Proof.Spectral.Huang.Skeleton.AllGenusCarrierWeight
import Papers.WP.Proof.Spectral.Huang.Skeleton.AllDeficitFactorials
import Papers.WP.Proof.Spectral.Huang.Skeleton.FullCuspLabelSum
import Papers.WP.Proof.Spectral.Huang.Raw.RecordCount

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.AllGenusWeightProof
open WP WP.External Finset RawFollowup

/-- Literal J.4(i),(ii) with one B and one envelope constant before every
genus, carrier, pattern, deficit and retained parameter. The square-root
normalization is the source P_b. No genus threshold or near-sector
restriction is imposed. -/
theorem source_labeled_and_deficit_weights (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n h₀ a₀ k : ℕ, 3 ≤ 2*h₀+a₀+k →
      ∀ p : CarrierPattern k, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      let P_b : ℝ := Θ*B^(p.blocks.card+2)*Real.sqrt (p.blocks.card:ℝ)*
        ((carrierComplexity h₀ a₀ k-1).factorial:ℝ)
      (∀ q : ComplementaryAllocation p g n h₀ a₀,
        q.labeledWeight G ≤ P_b *
          (∏ C : p.Block, (q.factorialIndex C).factorial : ℝ) /
            ((ambientFactorialIndex g n).factorial : ℝ) *
          ((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial))) ∧
      (∀ q : ComplementaryAllocation p g n h₀ a₀,
        n-q.cusps (largestBlock q) ≤ q.deficit+1 ∧
        (n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial) ≤
          min ((n+1:ℝ)^(q.deficit+1)) ((p.blocks.card+1:ℝ)^n) ∧
        q.labeledWeight G ≤ P_b*(n+1:ℝ)^(q.deficit+1)/
          (Nat.choose (ambientFactorialIndex g n) q.deficit:ℝ)) ∧
      (∀ d : ℕ,
        (∑ q ∈ (univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
          (fun q => q.deficit=d), q.labeledWeight G) ≤
          P_b*(p.blocks.card:ℝ)*(n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*p.blocks.card)/
            (Nat.choose (ambientFactorialIndex g n) d:ℝ)) := by
  classical
  obtain ⟨B,κ,hB,hκ,h⟩ := carrier_labeled_weight_bound P G
  refine ⟨B,κ,hB,hκ,?_⟩
  intro g hg n h₀ a₀ k hst p Θ hΘ hΘinv
  dsimp only
  let P_b : ℝ := Θ*B^(p.blocks.card+2)*Real.sqrt (p.blocks.card:ℝ)*
    ((carrierComplexity h₀ a₀ k-1).factorial:ℝ)
  have hb : (1:ℝ) ≤ (p.blocks.card:ℝ) := by
    exact_mod_cast p.blocks_nonempty.card_pos
  have hsqrt : (1:ℝ) ≤ Real.sqrt (p.blocks.card:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb
  have hPb : 0 ≤ P_b := by dsimp [P_b];positivity
  have hweight (q : ComplementaryAllocation p g n h₀ a₀) :
      q.labeledWeight G ≤ P_b *
        (∏ C : p.Block, (q.factorialIndex C).factorial : ℝ) /
          ((ambientFactorialIndex g n).factorial : ℝ) *
        ((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial)) := by
    have hr := h g hg n h₀ a₀ k hst p q Θ hΘ hΘinv
    let A : ℝ := Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ)
    have hA : 0 ≤ A := by dsimp [A];positivity
    have hAP : A ≤ P_b := by
      have ha := le_mul_of_one_le_right hA hsqrt
      convert ha using 1
      dsimp [A,P_b]
      ring
    apply hr.trans
    have hm := mul_le_mul_of_nonneg_right hAP
      (show 0 ≤ (∏ C : p.Block, (q.factorialIndex C).factorial : ℝ) /
        ((ambientFactorialIndex g n).factorial : ℝ) *
        ((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial)) by positivity)
    convert hm using 1 <;> dsimp [A] <;> push_cast <;> ring
  have hpoint (q : ComplementaryAllocation p g n h₀ a₀) :
      q.labeledWeight G ≤ P_b*(n+1:ℝ)^(q.deficit+1)/
        (Nat.choose (ambientFactorialIndex g n) q.deficit:ℝ) := by
    have hl := carrier_multinomial_near q hg hst
    have hf := allocation_factorial_all_deficits q hg hst
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hf hPb) hl (by positivity) (by positivity)
    apply (hweight q).trans
    convert hh using 1 <;> push_cast <;> ring
  refine ⟨hweight,?_,?_⟩
  · intro q
    exact ⟨outside_cusps_le_deficit q hg hst,
      le_min (carrier_multinomial_near q hg hst) (carrier_multinomial_deep q),hpoint q⟩
  · intro d
    have hsub : (∑ q ∈ (univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q => q.deficit=d), q.labeledWeight G) =
        ∑ q : DeficitAllocation p g n h₀ a₀ d, q.val.labeledWeight G :=
      Finset.sum_subtype (p := fun q : ComplementaryAllocation p g n h₀ a₀ => q.deficit=d)
        (univ.filter (fun q : ComplementaryAllocation p g n h₀ a₀ => q.deficit=d))
        (fun q => by simp) (fun q : ComplementaryAllocation p g n h₀ a₀ => q.labeledWeight G)
    rw [hsub]
    have hc : (Fintype.card (DeficitAllocation p g n h₀ a₀ d):ℝ) ≤
        (p.blocks.card:ℝ)*(d+3:ℝ)^(2*p.blocks.card) := by
      exact_mod_cast deficit_allocation_count p g n h₀ a₀ d hg hst
    calc
      _ ≤ ∑ _q : DeficitAllocation p g n h₀ a₀ d,
          P_b*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) := by
        apply sum_le_sum
        intro q _
        simpa only [q.property] using hpoint q.val
      _ = (Fintype.card (DeficitAllocation p g n h₀ a₀ d):ℝ)*
          (P_b*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) := by simp
      _ ≤ ((p.blocks.card:ℝ)*(d+3:ℝ)^(2*p.blocks.card))*
          (P_b*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring

end WP.V5.Spectral.AllGenusWeightProof
