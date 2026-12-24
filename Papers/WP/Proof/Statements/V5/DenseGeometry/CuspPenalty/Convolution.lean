import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ConvolutionDefinitions
import Papers.WP.Proof.Coefficients.V5StableGenusGamma.Vectors

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.DenseGeometry
namespace ConvolutionProof
open Finset WP.TightSeparating WP.V5.Stage1.StableGenusGamma

/-- Literal full positive finite composition sum, including its empty-tuple
value. This is the original sum, not a replacement recursive definition. -/
lemma empty_slots (D : ℕ) : gammaCompositionSum D 0=if D=0 then 1 else 0 := by
  simp [gammaCompositionSum,eq_comm]

/-- A positive original ordered vector contributes to the already proved
Gamma allocation through its literal deficits d_i-1. No parity/genus or
probability restriction is introduced. -/
lemma composition_le_allocation (D w : ℕ) :
    gammaCompositionSum D w ≤ gammaAllocation w (D-w) := by
  unfold gammaCompositionSum gammaAllocation
  change (∑ d : Fin w → Fin (D+1),
    if (∀i,1≤(d i).val) ∧ (∑i,(d i).val)=D then ∏i,gammaWeight (d i).val else 0)≤_
  rw [←sum_filter]
  apply sum_le_sum_of_injOn (fun d => encodeVector w (fun i => (d i).val-1))
  · intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    funext i
    apply Fin.ext
    have hi := congrArg (fun f : ℕ →₀ ℕ => f i.val) he
    simp only [encodeVector_apply] at hi
    have hai := ha'.1 i
    have hbi := hb'.1 i
    omega
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have ha' := (mem_filter.mp ha).2
    have hs : (∑i : Fin w,((a i).val-1))+w=D := by
      have hsum := congrArg (fun f : Fin w → ℕ => ∑i,f i)
        (funext (fun i => Nat.sub_add_cancel (ha'.1 i)))
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
      exact hsum.trans ha'.2
    exact encodeVector_mem_antidiagonal w _ _ (by omega)
  · intro a ha
    have ha' := (mem_filter.mp ha).2
    rw [encodeVector_prod w _ (fun j => gammaWeight (j+1))]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    rw [Nat.sub_add_cancel (ha'.1 i)]
  · intro v _hv _hnot
    exact prod_nonneg (fun i _ => (gammaWeight_pos (v i+1) (by omega)).le)

/-- Direct reuse of the exact existing finite Gamma convolution, retaining
the source square-root factor and all original D/w hypotheses. -/
lemma composition_sqrt_bound (D w : ℕ) (hDw : w≤D) :
    Real.sqrt (D : ℝ)*gammaCompositionSum D w ≤
      Real.sqrt (w : ℝ)*(3 : ℝ)^w*((D-w).factorial : ℝ) := by
  have h := gamma_allocation_sqrt_bound w (D-w)
  rw [Nat.sub_add_cancel hDw] at h
  exact (mul_le_mul_of_nonneg_left (composition_le_allocation D w) (Real.sqrt_nonneg _)).trans h

end ConvolutionProof

/-- EXACT full old R.12 statement, with the absolute constant chosen as 3. -/
theorem cusp_penalty_convolution_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ D w : ℕ, 1 ≤ w → w ≤ D →
      gammaCompositionSum D w ≤ C ^ w * Real.sqrt ((w : ℝ) / (D : ℝ)) *
        Real.Gamma ((D - w : ℕ) + 1 : ℝ) := by
  refine ⟨3,by norm_num,?_⟩
  intro D w hw hDw
  have hD : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
  have hroot : 0<Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD
  rw [Real.Gamma_nat_eq_factorial,Real.sqrt_div (Nat.cast_nonneg w)]
  have h : gammaCompositionSum D w ≤
      (Real.sqrt (w : ℝ)*(3 : ℝ)^w*((D-w).factorial : ℝ))/Real.sqrt (D : ℝ) := by
    apply (le_div_iff₀ hroot).2
    rw [mul_comm (gammaCompositionSum D w)]
    exact ConvolutionProof.composition_sqrt_bound D w hDw
  calc
    _ ≤ (Real.sqrt (w : ℝ)*(3 : ℝ)^w*((D-w).factorial : ℝ))/Real.sqrt (D : ℝ) := h
    _ = _ := by ring

end WP.V5.DenseGeometry
