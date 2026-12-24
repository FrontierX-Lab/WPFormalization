import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelUniform
import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelError

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Real

/-- Source's intrinsic per-pattern order, unrelated to a test support cutoff. -/
def intrinsicKernelOrder (R h a k : ℕ) : ℕ := R + carrierComplexity h a k + 1

lemma intrinsicKernelOrder_eq (R h a k : ℕ) :
    huangOrder R (carrierComplexity h a k : ℝ) = intrinsicKernelOrder R h a k := by
  simp only [huangOrder, Nat.ceil_natCast, intrinsicKernelOrder]

lemma intrinsic_order_budgets (R h a k : ℕ) (hst : 3 ≤ 2*h+a+k) :
    1 ≤ intrinsicKernelOrder R h a k ∧ R+1 ≤ intrinsicKernelOrder R h a k ∧
      k ≤ carrierComplexity h a k+2 ∧ 1 ≤ carrierComplexity h a k := by
  unfold intrinsicKernelOrder carrierComplexity
  omega

lemma intrinsic_pattern_blocks {k : ℕ} (p : CarrierPattern k) (R h a : ℕ)
    (hst : 3 ≤ 2*h+a+k) : p.blocks.card ≤ intrinsicKernelOrder R h a k+1 := by
  have hs := pattern_components_le_slots p
  have hb := intrinsic_order_budgets R h a k hst
  unfold intrinsicKernelOrder at *
  omega

/-- The exact source length exponent: k+2(R-delta)+2 <= 2t. -/
lemma intrinsic_record_length {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) :
    k+2*(R-r.val.deficit h a)+2 ≤ 2*intrinsicKernelOrder R h a k := by
  have hb := intrinsic_order_budgets R h a k hst
  have hd := record_complexity_le_deficit r hst
  have hr := r.property.2.2.2
  unfold intrinsicKernelOrder
  omega

end WP.V5.Spectral.RetainedProof
