import Papers.WP.Proof.Local.TwoRootSlots.Seams

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.PairSlots
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
open scoped Classical BigOperators ENNReal
variable {n r : ℕ} (D : MulticurveCutData n r) (hc : D.ConnectedWithin Finset.univ)
  (c d : Fin D.components) (hcd : c≠d)

/-- The two COMPLETE actual pattern/labelling fibres of the SAME original
D, with their separate k1! and k2! normalizations. Both physical loop germs
and the other-root blocks remain in each true fibre. -/
def pairPatternValue (v : ℝ≥0∞) : ℝ≥0∞:=
  ((WP.V5.ActualSlots.slotCount D c).factorial : ℝ≥0∞)⁻¹*
    ((WP.V5.ActualSlots.slotCount D d).factorial : ℝ≥0∞)⁻¹*
    ∑p1 : SlotPattern (WP.V5.ActualSlots.slotCount D c),
      ∑_lab1 : PatternFibre D c (connected_distinct_root_has_exterior D hc c d hcd.symm) p1,
        ∑p2 : SlotPattern (WP.V5.ActualSlots.slotCount D d),
          ∑_lab2 : PatternFibre D d (connected_distinct_root_has_exterior D hc d c hcd) p2,v

/-- Existing generic physical slot quotients genuinely supply BOTH root
factorials; no allIncident condition and no new torsor cardinality proof. -/
theorem pairPatternValue_eq (v : ℝ≥0∞) : pairPatternValue D hc c d hcd v=v:=by
  let heC:=connected_distinct_root_has_exterior D hc c d hcd.symm
  let heD:=connected_distinct_root_has_exterior D hc d c hcd
  change ((WP.V5.ActualSlots.slotCount D c).factorial : ℝ≥0∞)⁻¹*
    ((WP.V5.ActualSlots.slotCount D d).factorial : ℝ≥0∞)⁻¹*
    (∑p1 : SlotPattern (WP.V5.ActualSlots.slotCount D c),∑_lab1 : PatternFibre D c heC p1,
      ∑p2 : SlotPattern (WP.V5.ActualSlots.slotCount D d),∑_lab2 : PatternFibre D d heD p2,v)=v
  calc
    _=((WP.V5.ActualSlots.slotCount D c).factorial : ℝ≥0∞)⁻¹*
        ∑p1 : SlotPattern (WP.V5.ActualSlots.slotCount D c),∑_lab1 : PatternFibre D c heC p1,
          ((WP.V5.ActualSlots.slotCount D d).factorial : ℝ≥0∞)⁻¹*
            ∑p2 : SlotPattern (WP.V5.ActualSlots.slotCount D d),∑_lab2 : PatternFibre D d heD p2,v:=by
      simp_rw [Finset.mul_sum]
      simp only [mul_assoc]
    _=((WP.V5.ActualSlots.slotCount D c).factorial : ℝ≥0∞)⁻¹*
        ∑p1 : SlotPattern (WP.V5.ActualSlots.slotCount D c),∑_lab1 : PatternFibre D c heC p1,v:=by
      simp_rw [WP.V5.ActualSlots.actual_pattern_value_eq D d heD v]
    _=v:=WP.V5.ActualSlots.actual_pattern_value_eq D c heC v

/-- ANY two actual compatible pattern fibres on the SAME D carry the true
mutual seam bijection, with original edge and opposite-side identity. This
is a pointwise joint compatibility theorem, not a nominal reconstruction. -/
theorem pair_pattern_fibre_seams
    (p1 : SlotPattern (WP.V5.ActualSlots.slotCount D c))
    (p2 : SlotPattern (WP.V5.ActualSlots.slotCount D d))
    (lab1 : PatternFibre D c (connected_distinct_root_has_exterior D hc c d hcd.symm) p1)
    (lab2 : PatternFibre D d (connected_distinct_root_has_exterior D hc d c hcd) p2) :
    ∃e : {i : Fin (WP.V5.ActualSlots.slotCount D c)//oppositeVertex D c lab1.val i=d}≃
      {i : Fin (WP.V5.ActualSlots.slotCount D d)//oppositeVertex D d lab2.val i=c},
      ∀i,(lab2.val (e i).val).val=((lab1.val i.val).val.1,(lab1.val i.val).val.2.rev):=
  ⟨mutualSlotEquiv D c d lab1.val lab2.val,mutualSlotEquiv_physical_side D c d lab1.val lab2.val⟩

end WP.V5.Stage1.PairSlots
