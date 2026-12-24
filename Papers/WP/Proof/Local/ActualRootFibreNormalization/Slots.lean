import Papers.WP.Proof.Local.CutSlot.BoundaryCounts
import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! Complete finite boundary ordering for a GIVEN true descriptor and an
actual complete root half-side labelling. This is finite data, not a G-moduli
map, WP naturality, carrier classification or integral premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.RootFibre
open WP.External WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.Spectral
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
  (lab:Fin k≃CarrierSide D c)

/-- Every actual inherited cusp and EVERY formal positive half-side is
included. Two self-loop germs stay distinct even at equal physical lengths. -/
def fullBoundaryEquiv : Fin (cuspCount D c+k)≃Fin (D.boundaryCount c) :=
  let ec:Fin (cuspCount D c)≃{j:Fin n //D.cuspVertex j=c}:=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using cuspCount_eq D c)
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr ec lab).trans (Fintype.equivFin (D.Boundary c)))

lemma fullBoundary_cusp (j:Fin (cuspCount D c)) :
    ∃a:{j:Fin n //D.cuspVertex j=c},
      (Fintype.equivFin (D.Boundary c)).symm
        (fullBoundaryEquiv D c lab (Fin.castAdd k j))=Sum.inl a:=by
  let ec:Fin (cuspCount D c)≃{j:Fin n //D.cuspVertex j=c}:=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using cuspCount_eq D c)
  refine ⟨ec j,?_⟩
  dsimp only [fullBoundaryEquiv,Equiv.trans_apply]
  rw [finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,Sum.map_inl]
  exact (Fintype.equivFin (D.Boundary c)).symm_apply_apply (Sum.inl (ec j))

lemma fullBoundary_slot (i:Fin k) :
    (Fintype.equivFin (D.Boundary c)).symm
      (fullBoundaryEquiv D c lab (Fin.natAdd (cuspCount D c) i))=Sum.inr (lab i):=by
  dsimp only [fullBoundaryEquiv,Equiv.trans_apply]
  rw [finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr]
  exact (Fintype.equivFin (D.Boundary c)).symm_apply_apply (Sum.inr (lab i))

/-- Exactly the original zero pattern is sorted to the inherited cusp
prefix; positive boundary germs cannot be confused with cusp labels. -/
theorem fullBoundary_sort (i:Fin (cuspCount D c+k)) :
    fullBoundaryEquiv D c lab i∈zeroSlots D c ↔i.val<cuspCount D c:=by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · obtain ⟨a,ha⟩:=fullBoundary_cusp D c lab j
    exact iff_of_true ⟨a,ha⟩ j.isLt
  · apply iff_of_false
    · rintro ⟨a,ha⟩
      rw [fullBoundary_slot D c lab j] at ha
      cases ha
    · change ¬cuspCount D c+j.val<cuspCount D c
      omega

/-- The supplied physical edge length is copied to ALL its actual root
slots, including both self-paired slots; no factor or coordinate is lost. -/
theorem fullBoundary_lengths (x:Fin r→ℝ) :
    D.boundaryLengths x c∘fullBoundaryEquiv D c lab=
      carrierBoundaryLengths (cuspCount D c) (fun i=>x (edgeOf D c lab i)):=by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · obtain ⟨a,ha⟩:=fullBoundary_cusp D c lab j
    change (match (Fintype.equivFin (D.Boundary c)).symm
      (fullBoundaryEquiv D c lab (Fin.castAdd k j)) with
      | Sum.inl _=>0 | Sum.inr e=>x e.val.1)=_
    rw [ha]
    simp only [carrierBoundaryLengths,Fin.append_left]
  · change (match (Fintype.equivFin (D.Boundary c)).symm
      (fullBoundaryEquiv D c lab (Fin.natAdd (cuspCount D c) j)) with
      | Sum.inl _=>0 | Sum.inr e=>x e.val.1)=_
    rw [fullBoundary_slot]
    simp only [carrierBoundaryLengths,Fin.append_right]
    rfl

end WP.V5.RootFibre
