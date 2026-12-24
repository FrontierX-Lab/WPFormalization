import Papers.WP.Proof.Spectral.Huang.FirstOrderRecords.FirstOrderRecordStructure
import Papers.WP.Proof.Spectral.Huang.Records.RecordVolumeFactorization
import Mathlib.Data.Nat.Choose.Cast

noncomputable section
universe u v
namespace WP.V5.Spectral.FirstOrderRecordsProof
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof Finset

/-- The exact first-order label and physical volume normalization. This uses
all n>=0, including unavailable cusp allocations where choose(n,a)=0. There
is no small-component volume and no extra b!, pair orientation or factor2. -/
theorem first_order_record_prefactor {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1)(n:ℕ)(x:Fin k→ℝ) :
    recordPrefactor G r n x=(Nat.choose n a:ℝ)*wpVolume G h (a+k) (carrierBoundaryLengths a x) := by
  have hz := (first_order_record_coordinates r hst hd).2
  unfold recordPrefactor
  rw [first_order_outside r hst hd,first_order_no_small_blocks r hst hd,prod_empty,mul_one]
  simp only [hz,Nat.factorial_zero,Nat.cast_one,prod_const_one,mul_one]
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hfac:(a.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero a
  rw [mul_div_cancel_left₀ _ hfac]

/-- Exact label polynomial degree selector: only a=2 can contribute the
quadratic binomial factor among all surviving first-order carriers. -/
theorem first_order_label_cases {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hk:1 ≤ k)(hst:3 ≤ 2*h+a+k)
    (hd:r.val.deficit h a ≤ 1)(n:ℕ) :
    ((a=0 ∧ (Nat.choose n a:ℝ)=1) ∨
      (a=1 ∧ (Nat.choose n a:ℝ)=(n:ℝ)) ∨
      (h=0 ∧ a=2 ∧ k=1 ∧ (Nat.choose n a:ℝ)=(Nat.choose n 2:ℝ))) := by
  have hm := (first_order_record_euler r hst hd).1
  have ht := (complexity_one_types h a k hk hst).mp hm
  rcases ht with h0|h1|h2|h3
  · left;rcases h0 with ⟨_,rfl,_⟩;simp
  · right;left;rcases h1 with ⟨_,rfl,_⟩;simp
  · right;right;exact ⟨h2.1,h2.2.1,h2.2.2,by rw [h2.2.1]⟩
  · left;rcases h3 with ⟨_,rfl,_⟩;simp

end WP.V5.Spectral.FirstOrderRecordsProof
