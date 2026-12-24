import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyVectors
import Papers.WP.Proof.Critical.CutCuspLabels
import Papers.WP.Proof.Local.CutSlot.Counts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullPairSource
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)(M:EmptyMatching D c d p hEmpty)

/-- Each ORIGINAL individually-labelled cusp retains its first-root colour. -/
theorem empty_first_cusp_histogram:cutCuspHistogram M.1 (0:Fin 2)=cuspCount D c := by
  rw [cutCuspHistogram_eq_card,cuspCount_eq]
  exact (Fintype.card_congr (rootCuspEquiv M.2.2.val M.2.2.property.1)).symm

/-- The second root has its OWN literal cusp histogram, not just a total. -/
theorem empty_second_cusp_histogram:cutCuspHistogram M.1 (1:Fin 2)=cuspCount D d := by
  rw [cutCuspHistogram_eq_card,cuspCount_eq]
  exact (Fintype.card_congr (rootCuspEquiv M.2.2.val M.2.2.property.2)).symm

include M in
/-- No original cusp is lost in the empty-exterior branch. -/
theorem empty_all_cusps:
    cuspCount D c+cuspCount D d=n := by
  have h:=cutCuspHistogram_sum M.1
  rw [Fin.sum_univ_two,empty_first_cusp_histogram D c d p hEmpty M,
    empty_second_cusp_histogram D c d p hEmpty M] at h
  exact h

end WP.V5.Stage1.FullPairSource
