import Papers.WP.Proof.Local.TwoRootPhysicalEdges.Averaging

/-! Exact physical edge-rank accounting, BEFORE the finite r-sum.
Discarding an empty-rank indicator too early would lose coefficient one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelUpper
open WP.V5.CutEdgeReindex WP.V5.GenuineChildCut WP.V5.Stage1.PairEdges

/-- A mismatched physical edge cardinality contributes ZERO. If the ranks
agree, the true coordinate change cancels exactly the original r!. -/
theorem physical_edge_rank_identity (r s : ℕ) (W : ℝ)
    (f : PositiveLengths s→ℝ≥0∞) :
    (r.factorial : ℝ≥0∞)⁻¹*(∑e : Fin r≃Fin s,
      ∫⁻x : PositiveLengths r,f (positiveLengthEquiv e.symm x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
      if r=s then (∫⁻y : PositiveLengths s,f y*∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox s W)) else 0:=by
  classical
  by_cases hrs : r=s
  · subst s
    simpa only [ite_true] using physical_edge_order_factorial_cancel (Equiv.refl (Fin r)) W f
  · let _ : IsEmpty (Fin r≃Fin s):=⟨fun e=>hrs (by
      simpa only [Fintype.card_fin] using Fintype.card_congr e)⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,ite_eq_right hrs]

/-- Summing ALL original edge counts preserves coefficient one; the
canonical pattern occurs in exactly ONE r term, not once for every r. -/
theorem physical_edge_rank_sum (B s : ℕ) (W : ℝ) (f : PositiveLengths s→ℝ≥0∞) :
    (∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*(∑e : Fin r≃Fin s,
      ∫⁻x : PositiveLengths r,f (positiveLengthEquiv e.symm x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W)))=
      if s≤B then (∫⁻y : PositiveLengths s,f y*∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox s W)) else 0:=by
  simp_rw [physical_edge_rank_identity]
  by_cases hs : s≤B
  · rw [ite_eq_left hs,Finset.sum_eq_single s]
    · simp
    · intro r _hr hrs
      simp only [ite_eq_right hrs]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro r hr
    have hrs : r≠s:=by
      have hlt:=Finset.mem_range.mp hr
      omega
    exact ite_eq_right hrs

end WP.V5.Stage1.PairKernelUpper
