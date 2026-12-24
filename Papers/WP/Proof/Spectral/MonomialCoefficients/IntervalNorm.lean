import Papers.WP.Proof.Spectral.MonomialCoefficients.CoefficientBound
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.MonomialCoefficients
open Set Polynomial

/-- The literal sSup is a finite honest upper bound, using the actual
compact evaluation image; no arbitrary supplied norm or bound field. -/
lemma honest_interval_sup_bound (q : ℝ[X]) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ sSup {v : ℝ | ∃ x ∈ Icc 0 a, v=|q.eval x|} ∧
      ∀ x ∈ Icc 0 a, |q.eval x| ≤ sSup {v : ℝ | ∃ y ∈ Icc 0 a, v=|q.eval y|} := by
  have he : {v : ℝ | ∃ x ∈ Icc 0 a, v=|q.eval x|} = (fun x : ℝ => |q.eval x|) '' Icc 0 a := by
    ext v
    simp only [mem_setOf_eq,mem_image]
    exact ⟨fun ⟨x,hx,hv⟩ => ⟨x,hx,hv.symm⟩,fun ⟨x,hx,hv⟩ => ⟨x,hx,hv.symm⟩⟩
  have hb : BddAbove {v : ℝ | ∃ x ∈ Icc 0 a, v=|q.eval x|} := by
    rw [he]
    exact (isCompact_Icc.image q.continuous.abs).bddAbove
  have hz : |q.eval 0| ≤ sSup {v : ℝ | ∃ x ∈ Icc 0 a, v=|q.eval x|} :=
    le_csSup hb ⟨0,⟨le_rfl,ha⟩,rfl⟩
  exact ⟨(abs_nonneg _).trans hz,fun x hx => le_csSup hb ⟨x,hx,rfl⟩⟩

/-- Generic actual interval version, stronger than the source: Q=0 and
arbitrary constant coefficient are allowed and checked. The source adapter
retains its original Q>=1 and p(0)=0 premises unchanged. -/
lemma interval_monomial_coefficient_conversion (a : ℝ) (ha : 1 < a)
    (Q : ℕ) (p : ℝ[X]) (hdeg : p.natDegree ≤ Q) :
    (∑ j ∈ Finset.Icc 1 Q, |p.coeff j|) ≤ (7:ℝ)^Q*
      sSup {v : ℝ | ∃ x ∈ Icc 0 a, v=|p.divX.eval x|} := by
  let M := sSup {v : ℝ | ∃ x ∈ Icc 0 a, v=|p.divX.eval x|}
  have hnorm := honest_interval_sup_bound p.divX a (by linarith)
  change 0 ≤ M ∧ _ at hnorm
  by_cases hQ0 : Q=0
  · subst Q
    simpa only [Finset.Icc_eq_empty_of_lt (by norm_num : (0:ℕ)<1),Finset.sum_empty,pow_zero,one_mul] using hnorm.1
  · have hQ : 1 ≤ Q := by omega
    have hq : p.divX.natDegree ≤ Q-1 :=
      (natDegree_divX_eq_natDegree_tsub_one).trans_le (Nat.sub_le_sub_right hdeg 1)
    have hbound : ∀ x ∈ Icc (0:ℝ) 1, |p.divX.eval x| ≤ M :=
      fun x hx => hnorm.2 x ⟨hx.1,hx.2.trans ha.le⟩
    have hcoeff := coefficient_sum_le_six_pow p.divX (Q-1) hq M hbound
    rw [Nat.sub_add_cancel hQ] at hcoeff
    rw [positive_coefficient_sum_eq_divX]
    have hpower : (6:ℝ)^(Q-1) ≤ (7:ℝ)^Q := by
      calc
        (6:ℝ)^(Q-1) ≤ (7:ℝ)^(Q-1) := by gcongr <;> norm_num
        _ ≤ (7:ℝ)^Q := pow_le_pow_right₀ (by norm_num) (Nat.sub_le Q 1)
    exact hcoeff.trans (mul_le_mul_of_nonneg_right hpower hnorm.1)

#print axioms honest_interval_sup_bound
#print axioms interval_monomial_coefficient_conversion
end WP.V5.Spectral.MonomialCoefficients
