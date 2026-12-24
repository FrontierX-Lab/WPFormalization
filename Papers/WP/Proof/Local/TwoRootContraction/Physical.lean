import Papers.WP.Proof.Local.TwoRootContraction.Pattern
import Papers.WP.Proof.Local.CutSlot.Lengths

/-! Complete original physical edge/length/Jacobian dictionary for the ONE
combined pattern. Auxiliary contraction does not duplicate shared twists. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)
  (he : HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)

include hCover in
/-- All-incident is used ONLY on the auxiliary contraction and derived
from the original union of the TWO selected roots. -/
theorem contracted_all_edges_incident : ∀e : Fin r,∃b : Fin 2,
    (contractedCut D c d hcd).edgeVertex (e,b)=contractedRoot D c d hcd:=by
  intro e
  obtain ⟨b,hb⟩:=hCover e
  exact ⟨b,(contractVertex_eq_root_iff D c d hcd _).mpr hb⟩

/-- Each original physical edge is recovered exactly once; a shared seam
has two differently coloured slots but ONE original edge/twist variable. -/
def patternEdgeEquiv : (twoRootPattern D c d hcd labc labd he).Edge≃Fin r:=
  edgeEquiv (contractedCut D c d hcd) (contractedRoot D c d hcd) (combinedLab D c d hcd labc labd)
    (lab_exterior _ _ he _) (contracted_all_edges_incident D c d hcd hCover)

/-- The first original root's COMPLETE slot length vector is preserved. -/
theorem physical_slot_lengths_left (x : Fin r→ℝ) (i : Fin k1) :
    (twoRootPattern D c d hcd labc labd he).slotLengths
      (fun e=>x (patternEdgeEquiv D c d hcd labc labd he hCover e)) (Fin.castAdd k2 i)=
      x (labc i).val.1:=by
  have hh:=slotLengths_eq (contractedCut D c d hcd) (contractedRoot D c d hcd)
    (combinedLab D c d hcd labc labd) (lab_exterior _ _ he _) x (Fin.castAdd k2 i)
  simpa only [twoRootPattern,actualPattern,patternEdgeEquiv,edgeEquiv,Equiv.coe_ofBijective,edgeOf,combinedLab_left_germ] using hh

/-- The second original root's COMPLETE slot vector is preserved, using
SAME x on both germs of a physical seam or loop. -/
theorem physical_slot_lengths_right (x : Fin r→ℝ) (i : Fin k2) :
    (twoRootPattern D c d hcd labc labd he).slotLengths
      (fun e=>x (patternEdgeEquiv D c d hcd labc labd he hCover e)) (Fin.natAdd k1 i)=
      x (labd i).val.1:=by
  have hh:=slotLengths_eq (contractedCut D c d hcd) (contractedRoot D c d hcd)
    (combinedLab D c d hcd labc labd) (lab_exterior _ _ he _) x (Fin.natAdd k1 i)
  simpa only [twoRootPattern,actualPattern,patternEdgeEquiv,edgeEquiv,Equiv.coe_ofBijective,edgeOf,combinedLab_right_germ] using hh

/-- ONE original physical twist Jacobian, not the product of two
independently counted edge arrays. No exchange factor2 occurs. -/
theorem physical_twist_jacobian (x : Fin r→ℝ) :
    (twoRootPattern D c d hcd labc labd he).twistJacobian
      (fun e=>x (patternEdgeEquiv D c d hcd labc labd he hCover e))=∏e : Fin r,x e:=
  twistJacobian_eq (contractedCut D c d hcd) (contractedRoot D c d hcd)
    (combinedLab D c d hcd labc labd) (lab_exterior _ _ he _)
    (contracted_all_edges_incident D c d hcd hCover) x

include hCover in
/-- Exact original edge deficit, with Nat subtraction, from the TRUE
physical edge equivalence. Shared seams and all loop germs are counted once. -/
theorem physical_edge_deficit : r=k1+k2-(twoRootPattern D c d hcd labc labd he).selfPairs:=by
  have hcard:=Fintype.card_congr (patternEdgeEquiv D c d hcd labc labd he hCover)
  have hedge:=(twoRootPattern D c d hcd labc labd he).edge_count
  simpa only [Fintype.card_fin] using hcard.symm.trans hedge

end WP.V5.Stage1.TwoRootContraction
