import Papers.WP.Proof.Spectral.Huang.RawUpper.RawLogCosts

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP Finset

lemma slot_budget {k : ℕ} (p : CarrierPattern k) :
    2*p.pairs.card + ∑ B : p.Block, B.val.card = k := by
  classical
  have hd : Disjoint (p.val.1.biUnion id) (p.val.2.biUnion id) := by
    apply (disjoint_biUnion_left _ _ _).mpr
    intro A hA
    apply (disjoint_biUnion_right _ _ _).mpr
    intro B hB
    exact p.property.2.2.2.2.2.1 A hA B hB
  have hp : (p.val.1.biUnion id).card = 2*p.val.1.card := by
    calc
      _ = ∑ A ∈ p.val.1, A.card := card_biUnion
        (fun A hA B hB hne => p.property.2.2.2.1 A hA B hB hne)
      _ = _ := by
        rw [sum_congr rfl (fun A hA => p.property.1 A hA)]
        simp [mul_comm]
  have hb : (p.val.2.biUnion id).card = ∑ B : p.Block, B.val.card := by
    calc
      _ = ∑ B ∈ p.val.2, B.card := card_biUnion
        (fun A hA B hB hne => p.property.2.2.2.2.1 A hA B hB hne)
      _ = _ := (Finset.sum_coe_sort p.blocks (fun B => B.card)).symm
  have he := congrArg Finset.card p.property.2.2.2.2.2.2
  rw [card_union_of_disjoint hd,hp,hb] at he
  simpa only [CarrierPattern.pairs,card_univ,Fintype.card_fin] using he

lemma complementary_complexity_pos {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) :
    1 ≤ complexity (q.genus B) (q.cusps B+B.val.card) := by
  have h := q.property.2.2 B
  change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at h
  unfold complexity
  omega

/-- Exact Euler sum for the SAME carrier and complementary components. -/
lemma carrier_complexity_budget {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hst : 3 ≤ 2*h₀+a₀+k) :
    carrierComplexity h₀ a₀ k +
      ∑ B : p.Block, complexity (q.genus B) (q.cusps B+B.val.card) = complexity g n := by
  have hslot := slot_budget p
  have hg := q.property.2.1
  have hn := q.property.1
  change (∑ B : p.Block, q.genus B)+h₀+k = g+p.pairs.card+p.blocks.card at hg
  change (∑ B : p.Block, q.cusps B)+a₀=n at hn
  have hlocal (B : p.Block) : complexity (q.genus B) (q.cusps B+B.val.card)+2 =
      2*q.genus B+q.cusps B+B.val.card := by
    have h := q.property.2.2 B
    change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at h
    unfold complexity
    omega
  have hsum := congrArg (fun f : p.Block → ℕ => ∑ B, f B) (funext hlocal)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,
    ← mul_sum] at hsum
  unfold carrierComplexity complexity
  unfold complexity at hsum
  omega

lemma complementary_factorial_budget {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hst : 3 ≤ 2*h₀+a₀+k) :
    (∑ B : p.Block, q.factorialIndex B)+carrierComplexity h₀ a₀ k+p.blocks.card =
      2*g+n-2 := by
  have hc := carrier_complexity_budget q hst
  have hp (B : p.Block) : q.factorialIndex B+1 =
      complexity (q.genus B) (q.cusps B+B.val.card) := by
    have h := q.property.2.2 B
    change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at h
    unfold ComplementaryAllocation.factorialIndex complexity
    omega
  have he := congrArg (fun f : p.Block → ℕ => ∑ B, f B) (funext hp)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at he
  unfold complexity at hc
  unfold complexity at he
  omega

end WP.V5.Spectral.RawFollowup
