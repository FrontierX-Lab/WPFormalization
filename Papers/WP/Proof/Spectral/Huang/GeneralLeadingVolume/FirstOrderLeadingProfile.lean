import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.GeneralLeadingCoefficient
import Papers.WP.Proof.Spectral.Huang.FirstOrderRecords.FirstOrderKernelTerm

noncomputable section
universe u v
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.FirstOrderRecordsProof Finset

/-- The literal first record obeys the exact delta1 shifted-volume Euler
relation. Ambient cusp availability is used before taking a geometric profile. -/
lemma first_order_leading_dimensions {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)
    (hd:r.val.deficit h a ≤ 1)(n:ℕ)(hn:a ≤ n) :
    (n-a)+r.val.star.val.card+1=n+2*(h+k-(p.pairs.card+1)) := by
  have hm := (first_order_record_euler r hst hd).1
  have hs := first_order_slot_budget r hst hd
  have hp : 1 ≤ r.val.star.val.card := (p.block_nonempty r.val.star).card_pos
  unfold carrierComplexity at hm
  omega

/-- Exact native profile for ALL five first-order configurations, retaining
physical self-paired slots, original binomial labels and original 8pi^2. -/
theorem first_order_record_profile {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1)
    (n:ℕ)(hn:a ≤ n)(x:Fin k→ℝ)(hx:∀i,0 ≤ x i) :
    retainedRecordCoefficientTerm G r n 1 x=
      (Nat.choose n a:ℝ)*p.jacobian x*wpVolume G h (a+k) (carrierBoundaryLengths a x)/
        (8*Real.pi^2)*(∏i:Fin r.val.star.val.card,boundaryFactor 0 (blockLengths r.val.star x i)) := by
  have hp : 1 ≤ (n-a)+r.val.star.val.card := by
    have hs := (p.block_nonempty r.val.star).card_pos
    omega
  have hdims := first_order_leading_dimensions r hst hd n hn
  rw [first_order_actual_kernel_term G r hst hd n x,
    general_delta_one_leading_coefficient G n (h+k-(p.pairs.card+1)) (n-a)
      r.val.star.val.card hp hdims (blockLengths r.val.star x) (by
        intro i
        exact hx (r.val.star.val.orderEmbOfFin rfl i))]

/-- Native term dependence on n is EXACTLY choose(n,a), including unavailable
n<a where its actual factorial label is zero. No geometric Q0 is evaluated
outside its true shifted-volume Euler domain in the proof. -/
theorem first_order_record_binomial {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1)
    (n:ℕ)(x:Fin k→ℝ)(hx:∀i,0 ≤ x i) :
    retainedRecordCoefficientTerm G r n 1 x=
      (Nat.choose n a:ℝ)*retainedRecordCoefficientTerm G r a 1 x := by
  by_cases hn:a ≤ n
  · rw [first_order_record_profile G r hst hd n hn x hx,
      first_order_record_profile G r hst hd a le_rfl x hx,Nat.choose_self,Nat.cast_one,one_mul]
    ring
  · have hc:Nat.choose n a=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [first_order_actual_kernel_term G r hst hd n x,hc,Nat.cast_zero]
    ring

end WP.V5.Spectral.GeneralLeadingVolumeProof
