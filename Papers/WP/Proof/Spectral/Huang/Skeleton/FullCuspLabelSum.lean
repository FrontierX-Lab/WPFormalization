import Papers.WP.Proof.Spectral.Huang.Raw.LabelBounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.AllGenusWeightProof
open WP Finset

/-- Summing the literal cusp-label multinomial over every distribution, with
one slot for the carrier and one for each actual unordered exterior block. -/
theorem full_cusp_label_sum {k : ℕ} (p : CarrierPattern k) (n : ℕ) :
    (∑ f ∈ piAntidiag (univ : Finset (Option p.Block)) n,
      (n.factorial : ℝ) /
        ((f none).factorial * ∏ C : p.Block, (f (some C)).factorial : ℝ)) =
      (p.blocks.card + 1 : ℝ)^n := by
  classical
  have hh := Finset.sum_pow_eq_sum_piAntidiag
    (univ : Finset (Option p.Block)) (fun _ => (1 : ℕ)) n
  simp only [one_pow,prod_const_one,mul_one,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  have hr : (∑ f ∈ piAntidiag (univ : Finset (Option p.Block)) n,
      (Nat.multinomial univ f : ℝ)) = (Fintype.card (Option p.Block) : ℝ)^n := by
    exact_mod_cast hh.symm
  calc
    _ = ∑ f ∈ piAntidiag (univ : Finset (Option p.Block)) n,
        (Nat.multinomial univ f : ℝ) := by
      apply sum_congr rfl
      intro f hf
      have hs := (mem_piAntidiag.mp hf).1
      have he := RawFollowup.factorial_quotient_eq_multinomial f n hs
      simpa only [Fintype.prod_option, Nat.cast_mul, Nat.cast_prod] using he
    _ = _ := by
      simpa only [Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one] using hr

/-- Restricting to any carrier cusp count preserves the full-label upper
bound. The summation is over actual cusp allocations, not a pointwise
multinomial estimate or a sum with genus multiplicities. -/
theorem fixed_carrier_cusp_label_sum {k : ℕ} (p : CarrierPattern k) (n a₀ : ℕ) :
    (∑ f ∈ (piAntidiag (univ : Finset (Option p.Block)) n).filter
      (fun f => f none = a₀),
      (n.factorial : ℝ) / ((a₀.factorial : ℝ) *
        ∏ C : p.Block, (f (some C)).factorial)) ≤ (p.blocks.card + 1 : ℝ)^n := by
  classical
  calc
    _ = ∑ f ∈ (piAntidiag (univ : Finset (Option p.Block)) n).filter
        (fun f => f none = a₀),
        (n.factorial : ℝ) /
          ((f none).factorial * ∏ C : p.Block, (f (some C)).factorial : ℝ) := by
      apply sum_congr rfl
      intro f hf
      rw [(mem_filter.mp hf).2]
    _ ≤ ∑ f ∈ piAntidiag (univ : Finset (Option p.Block)) n,
        (n.factorial : ℝ) /
          ((f none).factorial * ∏ C : p.Block, (f (some C)).factorial : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := full_cusp_label_sum p n

end WP.V5.Spectral.AllGenusWeightProof
