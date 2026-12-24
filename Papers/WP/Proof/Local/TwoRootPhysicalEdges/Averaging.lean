import Papers.WP.Proof.Local.TwoRootPhysicalEdges.Descriptor
import Papers.WP.Proof.Local.CutEdgeReindex.Averaging

/-! One common physical length change and exact r! cancellation. The two
source roots never acquire independent coordinates on a shared seam. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairEdges
open WP.V5.CutEdgeReindex WP.V5.GenuineChildCut

/-- The literal Jacobian occurs ONCE. The unchanged restricted measure
and all original nonnegative test weights are preserved. -/
theorem physical_box_integral_reindex {r s : ℕ} (e : Fin r≃Fin s) (W : ℝ)
    (f : PositiveLengths s→ℝ≥0∞) :
    (∫⁻x : PositiveLengths r,f (positiveLengthEquiv e.symm x)*∏i,ENNReal.ofReal (x.val i)
      ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∫⁻y : PositiveLengths s,f y*∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox s W):=by
  have heq (x : PositiveLengths r) :
      (∏i : Fin s,ENNReal.ofReal ((positiveLengthEquiv e.symm x).val i))=
        ∏i : Fin r,ENNReal.ofReal (x.val i):=
    e.symm.prod_comp (fun i=>ENNReal.ofReal (x.val i))
  simp_rw [←heq]
  exact (positiveLengthEquiv_box_measurePreserving e.symm W).lintegral_comp_emb
    (positiveLengthEquiv e.symm).measurableEmbedding
    (fun y=>f y*∏i,ENNReal.ofReal (y.val i))

/-- Summing the actual edge order and then multiplying by 1/r! gives
coefficient exactly one, even for infinite NN integrals. -/
theorem physical_edge_order_factorial_cancel {r s : ℕ} (e0 : Fin r≃Fin s) (W : ℝ)
    (f : PositiveLengths s→ℝ≥0∞) :
    (r.factorial : ℝ≥0∞)⁻¹*(∑e : Fin r≃Fin s,
      ∫⁻x : PositiveLengths r,f (positiveLengthEquiv e.symm x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∫⁻y : PositiveLengths s,f y*∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox s W):=by
  have hrs : r=s:=by simpa only [Fintype.card_fin] using Fintype.card_congr e0
  subst s
  simp only [physical_box_integral_reindex,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero r)
    (ENNReal.natCast_ne_top _),one_mul]

/-- The upper-bound form also covers an unrealizable edge cardinality;
an empty edge-order fibre contributes zero, rather than a fabricated 1. -/
theorem physical_edge_order_factorial_le (r s : ℕ) (W : ℝ)
    (f : PositiveLengths s→ℝ≥0∞) :
    (r.factorial : ℝ≥0∞)⁻¹*(∑e : Fin r≃Fin s,
      ∫⁻x : PositiveLengths r,f (positiveLengthEquiv e.symm x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))≤
      ∫⁻y : PositiveLengths s,f y*∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox s W):=by
  classical
  by_cases he : Nonempty (Fin r≃Fin s)
  · exact le_of_eq (physical_edge_order_factorial_cancel he.some W f)
  · let _ : IsEmpty (Fin r≃Fin s):=⟨fun e=>he ⟨e⟩⟩
    simp

end WP.V5.Stage1.PairEdges
