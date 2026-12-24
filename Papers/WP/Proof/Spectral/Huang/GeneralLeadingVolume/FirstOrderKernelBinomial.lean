import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.FirstOrderLeadingProfile
import Papers.WP.Proof.Spectral.Huang.LocalRecords.RetainedKernelExpansion

noncomputable section
universe u v
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.FirstOrderRecordsProof Finset

/-- Exact finite restriction removal when the omitted terms are zero. -/
lemma subtype_sum_of_zero_outside {ι:Type*}[Fintype ι](P:ι→Prop)[DecidablePred P]
    (F:ι→ℝ)(hF:∀i,¬P i→F i=0) :
    (∑i:{i//P i},F i.val)=∑i:ι,F i := by
  classical
  rw [←Finset.sum_subtype (univ.filter P) (by simp) F]
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  exact hF i (by intro hP;exact hn (mem_filter.mpr ⟨hi,hP⟩))

lemma first_record_coefficient_zero_above_one {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)
    (hd:¬r.val.deficit h a ≤ 1)(n:ℕ)(x:Fin k→ℝ) :
    retainedRecordCoefficientTerm G r n 1 x=0 := by
  unfold retainedRecordCoefficientTerm
  rw [ite_eq_right hd,mul_zero]

/-- Unavailable cusp allocations are omitted before any local geometric
profile is invoked. Their literal coefficient is zero by the original label. -/
lemma first_record_coefficient_zero_unavailable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k)(n:ℕ)(hn:¬r.val.outside a ≤ n)(x:Fin k→ℝ) :
    retainedRecordCoefficientTerm G r n 1 x=0 := by
  by_cases hd:r.val.deficit h a ≤ 1
  · have ho:=first_order_outside r hst hd
    have hc:Nat.choose n a=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [first_order_actual_kernel_term G r hst hd n x,hc,Nat.cast_zero]
    ring
  · exact first_record_coefficient_zero_above_one G r hd n x

/-- Exact full native j1 kernel binomial dependence, for every stable carrier,
every R including0, every n including unavailable allocations, and every
nonnegative physical slot vector. This is a finite-sum identity, not a bound. -/
theorem first_order_full_kernel_binomial {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}(p:CarrierPattern k)(h a R:ℕ)(hst:3 ≤ 2*h+a+k)
    (n:ℕ)(x:Fin k→ℝ)(hx:∀i,0 ≤ x i) :
    retainedKernelCoefficient G p n h a R 1 x=
      (Nat.choose n a:ℝ)*retainedKernelCoefficient G p a h a R 1 x := by
  classical
  unfold retainedKernelCoefficient
  change (∑r:{r:RetainedRecord p h a R//r.val.outside a ≤ n},
    retainedRecordCoefficientTerm G r.val n 1 x)=
    (Nat.choose n a:ℝ)*∑r:{r:RetainedRecord p h a R//r.val.outside a ≤ a},
      retainedRecordCoefficientTerm G r.val a 1 x
  rw [subtype_sum_of_zero_outside _ _ (fun r hr=>first_record_coefficient_zero_unavailable G r hst n hr x),
    subtype_sum_of_zero_outside _ _ (fun r hr=>first_record_coefficient_zero_unavailable G r hst a hr x),
    mul_sum]
  apply sum_congr rfl
  intro r _hr
  by_cases hd:r.val.deficit h a ≤ 1
  · exact first_order_record_binomial G r hst hd n x hx
  · rw [first_record_coefficient_zero_above_one G r hd n x,
      first_record_coefficient_zero_above_one G r hd a x,mul_zero]

end WP.V5.Spectral.GeneralLeadingVolumeProof
