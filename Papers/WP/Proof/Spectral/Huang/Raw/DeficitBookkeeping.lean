import Papers.WP.Proof.Spectral.Huang.Raw.LabelBounds

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP Finset

def largestBlock {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) : p.Block :=
  Classical.choose (Finset.exists_mem_eq_sup univ univ_nonempty q.factorialIndex)

lemma largestBlock_sup {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) :
    univ.sup q.factorialIndex = q.factorialIndex (largestBlock q) :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup univ univ_nonempty q.factorialIndex)).2

lemma factorial_budget_N {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) :
    (∑B:p.Block,q.factorialIndex B)+carrierComplexity h₀ a₀ k+p.blocks.card =
      ambientFactorialIndex g n+1 := by
  have h := complementary_factorial_budget q hst
  unfold ambientFactorialIndex
  omega

lemma largest_deficit_identity {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) :
    q.deficit+q.factorialIndex (largestBlock q) = ambientFactorialIndex g n := by
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hm : 1 ≤ carrierComplexity h₀ a₀ k := by unfold carrierComplexity; omega
  have he := factorial_budget_N q hg hst
  have hl : q.factorialIndex (largestBlock q) ≤ ∑B:p.Block,q.factorialIndex B :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hmax : univ.sup q.factorialIndex ≤ ambientFactorialIndex g n := by
    rw [largestBlock_sup q]
    omega
  change (ambientFactorialIndex g n)-univ.sup q.factorialIndex+
    q.factorialIndex (largestBlock q) = ambientFactorialIndex g n
  rw [←largestBlock_sup q]
  omega

lemma deficit_ge_carrier {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) : carrierComplexity h₀ a₀ k ≤ q.deficit := by
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hi := largest_deficit_identity q hg hst
  have he := factorial_budget_N q hg hst
  have hl : q.factorialIndex (largestBlock q) ≤ ∑B:p.Block,q.factorialIndex B :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  omega

lemma small_factorial_budget {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) :
    (∑B ∈ univ.erase (largestBlock q),q.factorialIndex B)+
      carrierComplexity h₀ a₀ k+p.blocks.card = q.deficit+1 := by
  classical
  have he := factorial_budget_N q hg hst
  have hi := largest_deficit_identity q hg hst
  have hs := sum_erase_add univ q.factorialIndex (mem_univ (largestBlock q))
  omega

lemma small_parameters_bound {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) (B : p.Block) (hB : B ≠ largestBlock q) :
    q.genus B < q.deficit+3 ∧ q.cusps B < q.deficit+3 := by
  classical
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hm : 1 ≤ carrierComplexity h₀ a₀ k := by unfold carrierComplexity; omega
  have hs := small_factorial_budget q hg hst
  have hmem : B ∈ univ.erase (largestBlock q) := mem_erase.mpr ⟨hB,mem_univ _⟩
  have hl := single_le_sum (fun C (_:C ∈ univ.erase (largestBlock q)) =>
    Nat.zero_le (q.factorialIndex C)) hmem
  have hc := q.property.2.2 B
  change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at hc
  have hk : 1 ≤ B.val.card := (p.block_nonempty B).card_pos
  unfold ComplementaryAllocation.factorialIndex at hl hs
  omega

/-- The exact source outside-cusp exponent, independent of cusp density. -/
lemma outside_cusps_le_deficit {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) : n-q.cusps (largestBlock q) ≤ q.deficit+1 := by
  classical
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hbk : p.blocks.card ≤ k := RawUpper.pattern_blocks_card_le p
  have hm : a₀+p.blocks.card ≤ carrierComplexity h₀ a₀ k+2 := by
    unfold carrierComplexity
    omega
  have hs := small_factorial_budget q hg hst
  have hcusps := q.property.1
  change (∑B:p.Block,q.cusps B)+a₀=n at hcusps
  have he := sum_erase_add univ q.cusps (mem_univ (largestBlock q))
  have hloc (B : p.Block) : q.cusps B ≤ q.factorialIndex B+2 := by
    have hc := q.property.2.2 B
    change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at hc
    have hk : 1 ≤ B.val.card := (p.block_nonempty B).card_pos
    unfold ComplementaryAllocation.factorialIndex
    omega
  have hsum := sum_le_sum (fun B (_:B ∈ univ.erase (largestBlock q)) => hloc B)
  simp only [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ (largestBlock q)),
    card_univ,Fintype.card_coe,smul_eq_mul] at hsum
  omega

lemma carrier_multinomial_near {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) :
    (n.factorial:ℝ)/((a₀.factorial:ℝ)*∏B:p.Block,(q.cusps B).factorial) ≤
      (n+1:ℝ)^(q.deficit+1) :=
  (carrier_multinomial_outside q (largestBlock q)).trans
    (pow_le_pow_right₀ (by norm_num) (outside_cusps_le_deficit q hg hst))

end WP.V5.Spectral.RawFollowup
