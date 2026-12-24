import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders
import Papers.WP.Proof.Spectral.Huang.Scalar.RetainedCostBudget

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP Finset

/-- The actual record's fixed scalar cost from its proved one-record error. -/
def recordCost (B:ℝ)(c:ℕ){k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R) : ℝ :=
  let δ := r.val.deficit h a
  let L := R-δ+r.val.shift h+δ+1
  B^δ*(δ.factorial:ℝ)*(((c*L:ℕ):ℝ)^(c*(R-δ+1)))

/-- Uniform compression of the actual finite record-cost sum. The constant
is fixed before all geometric/ambient parameters, including unavailable labels. -/
theorem actual_record_cost_sum (B:ℝ)(c:ℕ)(hB:1 ≤ B)(hc:2 ≤ c) :
    ∃ D:ℕ,8 ≤ D ∧ ∀{k:ℕ}(p:CarrierPattern k)(h a R n ρ:ℕ),
      3 ≤ 2*h+a+k → 1 ≤ ρ → R+1 ≤ ρ → p.blocks.card ≤ ρ+1 →
      (∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},recordCost B c r.val) ≤
        (((D*ρ:ℕ):ℝ)^(D*ρ)) := by
  obtain ⟨D,hD,_hDc,hbudget⟩ := retained_record_cost_budget B c hB hc
  refine ⟨D,hD,?_⟩
  intro k p h a R n ρ hst hρ hR hb
  let K:ℝ := (p.blocks.card:ℝ)*(R+3:ℝ)^(2*p.blocks.card)
  let Q:ℝ := (((D*ρ:ℕ):ℝ)^(D*ρ))
  have hbpos : (0:ℝ)<p.blocks.card := by exact_mod_cast p.blocks_nonempty.card_pos
  have hK : 0<K := by dsimp [K];positivity
  have hcardNat : Fintype.card {r:RetainedRecord p h a R // r.val.outside a ≤ n} ≤
      p.blocks.card*(R+3)^(2*p.blocks.card) :=
    (Fintype.card_subtype_le _).trans (record_card_bound p h a R)
  have hcard : (Fintype.card {r:RetainedRecord p h a R // r.val.outside a ≤ n}:ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast hcardNat
  have hs (r:{r:RetainedRecord p h a R // r.val.outside a ≤ n}) : recordCost B c r.val*K ≤ Q := by
    have hh := hbudget ρ R (r.val.val.deficit h a) (r.val.val.shift h) p.blocks.card hρ hR
      r.val.property.2.2.2 (record_shift_le_order r.val hst) hb
    exact hh
  have hsum : (∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},recordCost B c r.val)*K ≤ Q*K := by
    calc
      _ = ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},recordCost B c r.val*K := by rw [sum_mul]
      _ ≤ ∑_r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},Q := sum_le_sum (fun r hr=>hs r)
      _ = (Fintype.card {r:RetainedRecord p h a R // r.val.outside a ≤ n}:ℝ)*Q := by simp
      _ ≤ K*Q := mul_le_mul_of_nonneg_right hcard (by dsimp [Q];positivity)
      _ = _ := mul_comm _ _
  exact (mul_le_mul_iff_left₀ hK).mp hsum

end WP.V5.Spectral.RetainedProof
