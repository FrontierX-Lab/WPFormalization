import Papers.WP.Proof.Spectral.Huang.RecordCounting.SourceRecordCounting
import Papers.WP.Proof.Spectral.Huang.RecordPrefactor.SourceRecordPrefactor
import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.IntrinsicKernelOrders

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup

def RecordKernelBookkeeping : Prop :=
  ∀ {k : ℕ} (p : CarrierPattern k) (h a R n : ℕ) (r : RetainedRecord p h a R),
    3 ≤ 2*h+a+k → r.val.outside a ≤ n →
      r.val.shift h ≤ intrinsicKernelOrder R h a k ∧
      n+2*r.val.shift h-r.val.deficit h a=n-r.val.outside a+r.val.star.val.card ∧
      r.val.star.val.card ≤ n-r.val.outside a+r.val.star.val.card ∧
      1 ≤ r.val.star.val.card ∧
      r.val.outside a+(R-r.val.deficit h a)+1 ≤ R+2 ∧
      R-r.val.deficit h a+r.val.shift h+r.val.deficit h a+1 ≤ 2*intrinsicKernelOrder R h a k ∧
      k+2*(R-r.val.deficit h a)+2 ≤ 2*intrinsicKernelOrder R h a k

theorem source_record_kernel_bookkeeping : RecordKernelBookkeeping := by
  intro k p h a R n r hst hn
  have hshift := record_shift_le_order r hst
  have hout := record_shift_outside_budget r hst
  have hδ := r.property.2.2.2
  have hcount := record_marked_count r hst n hn
  have hstar : 1 ≤ r.val.star.val.card := (p.block_nonempty r.val.star).card_pos
  have ht := intrinsic_order_budgets R h a k hst
  have hlen := intrinsic_record_length r hst
  refine ⟨by omega, hcount.1, by omega, hstar, by omega, ?_, hlen⟩
  unfold intrinsicKernelOrder
  omega

theorem retained_record_empty_above_order {k : ℕ} (p : CarrierPattern k) (h a R : ℕ)
    (hst : 3 ≤ 2*h+a+k) (hR : R < carrierComplexity h a k) : IsEmpty (RetainedRecord p h a R) := by
  refine ⟨?_⟩
  intro r
  have hm := record_complexity_le_deficit r hst
  have hδ := r.property.2.2.2
  omega

theorem reconstruction_from_intrinsic_domain (C g n h a k R : ℕ) (hC : 8 ≤ C)
    (hdom : ((C*intrinsicKernelOrder R h a k : ℕ) : ℝ)^C*(n+1 : ℝ) ≤ g) :
    2*R < ambientFactorialIndex g n ∧
      ∀ (p : CarrierPattern k) (r : RetainedRecord p h a R), 3 ≤ 2*h+a+k → r.val.shift h < g := by
  have hd : ((C*huangOrder R (carrierComplexity h a k : ℝ) : ℕ) : ℝ)^C*(n+1 : ℝ) ≤ g := by
    simpa only [intrinsicKernelOrder_eq] using hdom
  have hg := unabsorbed_reconstruction_genus C R n g (carrierComplexity h a k : ℝ) hC hd
  refine ⟨by unfold ambientFactorialIndex; omega, ?_⟩
  intro p r hs
  have hh := record_shift_le_order r hs
  omega

end WP.V5.Spectral.RetainedProof
