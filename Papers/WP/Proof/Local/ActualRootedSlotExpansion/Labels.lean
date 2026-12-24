import Papers.WP.Proof.Local.SlotPatternQuotient.Fibres

/-! The complete physical halfside catalogue of a genuine cut root. The
cardinality is computed from the SAME D; loop germs remain separate. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators ENNReal
namespace WP.V5.ActualSlots
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)

def slotCount : ℕ:=Fintype.card (CarrierSide D c)

def canonicalLab : Fin (slotCount D c)≃CarrierSide D c:=
  (Fintype.equivFin (CarrierSide D c)).symm

/-- A full physical slot quotient, retaining all k! actual labellings. -/
def labelledValue (v:ℝ≥0∞) : ℝ≥0∞:=
  (((slotCount D c).factorial:ℝ≥0∞)⁻¹)*
    ∑_lab:Fin (slotCount D c)≃CarrierSide D c,v

theorem labelledValue_eq (v:ℝ≥0∞) : labelledValue D c v=v := by
  unfold labelledValue
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    physical_labellings_card D c (canonicalLab D c)]
  rw [←mul_assoc,ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.factorial_ne_zero (slotCount D c)) (by simp),one_mul]

/-- All labelled patterns occur with their ACTUAL compatibility fibres.
No independent loop/block factor is inserted or cancelled by assertion. -/
theorem labelledValue_eq_all_patterns (he:HasExterior D c) (v:ℝ≥0∞) :
    labelledValue D c v=
      (((slotCount D c).factorial:ℝ≥0∞)⁻¹)*
        ∑p:SlotPattern (slotCount D c),∑_lab:PatternFibre D c he p,v := by
  unfold labelledValue
  rw [sum_all_patterns D c he (fun _=>v)]

theorem actual_pattern_value_eq (he:HasExterior D c) (v:ℝ≥0∞) :
    (((slotCount D c).factorial:ℝ≥0∞)⁻¹)*
      (∑p:SlotPattern (slotCount D c),∑_lab:PatternFibre D c he p,v)=v :=
  (labelledValue_eq_all_patterns D c he v).symm.trans (labelledValue_eq D c v)

end WP.V5.ActualSlots
