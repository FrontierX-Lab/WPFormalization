import Papers.WP.Proof.Spectral.Huang.QuadraticCarrier.QuadraticKernelTerm
import Papers.WP.Proof.Spectral.Huang.LocalRecords.RetainedKernelExpansion

noncomputable section
universe u v
namespace WP.V5.Spectral.QuadraticCarrierProof
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof Finset Real

/-- The ENTIRE actual retained first-order kernel on a two-cusp one-boundary
carrier. Small n has no available record; otherwise precisely one record.
No genus, support cutoff, or desired kernel conclusion is a premise. -/
theorem quadratic_retained_kernel {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (p:CarrierPattern 1)(n R:ℕ)(hR:1 ≤ R)(x:Fin 1→ℝ)(hx0:0 < x 0) :
    retainedKernelCoefficient G p n 0 2 R 1 x=
      (Nat.choose n 2:ℝ)*wpVolume G 0 3 (carrierBoundaryLengths 2 x)*
        (sinh (x 0/2)/(4*Real.pi^2)) := by
  classical
  unfold retainedKernelCoefficient
  change (∑r:{r:RetainedRecord p 0 2 R // r.val.outside 2 ≤ n},
    retainedRecordCoefficientTerm G r.val n 1 x)=_
  by_cases hn:2 ≤ n
  · let r0:=quadraticRecord p R hR
    let rIndex:{r:RetainedRecord p 0 2 R // r.val.outside 2 ≤ n}:=
      ⟨r0,by rw [quadratic_record_outside];exact hn⟩
    calc
      _ = retainedRecordCoefficientTerm G r0 n 1 x := by
        apply sum_eq_single rIndex
        · intro r _hr hne
          exact False.elim (hne (Subtype.ext (quadratic_record_unique r.val r0)))
        · intro hnot
          exact False.elim (hnot (mem_univ _))
      _ = _ := quadratic_actual_record_term G r0 n hn x hx0
  · rw [Nat.choose_eq_zero_of_lt (show n<2 by omega),Nat.cast_zero,zero_mul,zero_mul]
    apply sum_eq_zero
    intro r _hr
    have ha:=r.property
    rw [quadratic_record_outside] at ha
    omega

/-- Exact all-n polynomiality of this actual kernel, with its intrinsic
coefficient fixed at n=2,R=1 rather than chosen by an existence theorem. -/
theorem quadratic_kernel_polynomial {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (p:CarrierPattern 1)(n R:ℕ)(hR:1 ≤ R)(x:Fin 1→ℝ)(hx0:0 < x 0) :
    retainedKernelCoefficient G p n 0 2 R 1 x=
      (Nat.choose n 2:ℝ)*retainedKernelCoefficient G p 2 0 2 1 1 x := by
  rw [quadratic_retained_kernel G p n R hR x hx0,
    quadratic_retained_kernel G p 2 1 le_rfl x hx0]
  norm_num only [Nat.choose_self,Nat.cast_one,one_mul]
  ring

end WP.V5.Spectral.QuadraticCarrierProof
