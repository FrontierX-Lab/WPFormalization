import Papers.WP.Proof.Local.CutEdgeReindex.LengthMeasure

/-! The exact r! integral averaging on the ORIGINAL physical length box.
It is a change-of-variables identity, not an assumed cut-record bijection. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.CutEdgeReindex
variable (r:ℕ)(W:ℝ)

/-- All NN integrals are allowed to be infinite. The finite, nonzero r!
cancels only after the REAL physical coordinate changes have been proved. -/
theorem NN_edge_permutation_average (f:WP.V5.DecoratedCutCandidate.PositiveLengths r→ℝ≥0∞) :
    (r.factorial:ℝ≥0∞)⁻¹*
      (∑e:Equiv.Perm (Fin r),∫⁻x,f (positiveLengthEquiv e x)
        ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
      ∫⁻x,f x ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W) := by
  have h(e:Equiv.Perm (Fin r)):
      (∫⁻x,f (positiveLengthEquiv e x)
        ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
      ∫⁻x,f x ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W):=
    (positiveLengthEquiv_box_measurePreserving e W).lintegral_comp_emb
      (positiveLengthEquiv e).measurableEmbedding f
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero r) (by simp),one_mul]

/-- Actual signed integrability on EVERY reordered box is a conclusion
from genuine integrability of the original function, before cancellation. -/
theorem signed_edge_permutation_average (f:WP.V5.DecoratedCutCandidate.PositiveLengths r→ℝ)
    (hf:Integrable f ((WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W))) :
    (∀e:Equiv.Perm (Fin r),Integrable (fun x=>f (positiveLengthEquiv e x))
      ((WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W))) ∧
    (r.factorial:ℝ)⁻¹*(∑e:Equiv.Perm (Fin r),∫x,f (positiveLengthEquiv e x)
      ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
      ∫x,f x ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W) := by
  refine ⟨fun e=>?_,?_⟩
  · exact ((positiveLengthEquiv_box_measurePreserving e W).integrable_comp_emb
      (positiveLengthEquiv e).measurableEmbedding).2 hf
  · have h(e:Equiv.Perm (Fin r)):
        (∫x,f (positiveLengthEquiv e x)
          ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
        ∫x,f x ∂(WP.V5.GenuineChildCut.positiveLengthMeasure (r:=r)).restrict (physicalBox r W):=
      (positiveLengthEquiv_box_measurePreserving e W).integral_comp
        (positiveLengthEquiv e).measurableEmbedding f
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero r),one_mul]

end WP.V5.CutEdgeReindex
