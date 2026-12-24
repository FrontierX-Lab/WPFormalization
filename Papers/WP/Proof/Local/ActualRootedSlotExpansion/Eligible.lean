import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Labels
import Papers.WP.Proof.Local.EligibleRootProfile.Exterior
import Papers.WP.Proof.Local.GenuineCutSupport.Objects
import Papers.WP.Proof.Local.CarrierRootAutomorphisms.Flips

/-! The actual complexity budget supplies exterior slots and the STRONG
root automorphism threshold. No root invariance or exterior result is a
field of the WP source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set
open scoped Classical BigOperators ENNReal
namespace WP.V5.ActualSlots
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
open WP.V5.CutSupport WP.V5.Stage1.CarrierCount WP.V5.Stage1.EligibleProfile
variable {n r:ℕ}(D:MulticurveCutData n r)(M g:ℕ)
  (hConnected:D.ConnectedWithin Finset.univ)
  (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
  (c:Fin D.components)(hc:legitimateRoot D M c)

include hc

theorem legitimate_mem_eligible : c∈eligibleRoots D M :=
  (mem_eligibleRoots D M c).mpr ⟨hc.2,hc.1⟩

include hConnected hEuler hLarge in
theorem legitimateExterior : HasExterior D c :=
  exterior_of_lab D c (canonicalLab D c)
    (eligible_root_has_exterior D M g c (canonicalLab D c)
      (legitimate_mem_eligible D M c hc) hLarge hConnected hEuler)

include hLarge in
theorem legitimate_strong_root_threshold : 2*D.genus c+slotCount D c<g := by
  have hs:=physical_slot_count_le_boundaryCount D c (canonicalLab D c)
  have hb:=hc.2
  omega

include hConnected hEuler hLarge in
theorem legitimate_physical_slots_positive : 0<slotCount D c := by
  obtain ⟨s,_hs⟩:=legitimateExterior D M g hConnected hEuler hLarge c hc
  exact Fintype.card_pos_iff.mpr ⟨s⟩

include hConnected hEuler hLarge in
/-- The complete actual loop factor follows from true root/vertex
rigidity at 2*h+k<g. The weaker h+k<g is not used for this conclusion. -/
theorem legitimate_pattern_orientationIndex
    (lab:Fin (slotCount D c)≃CarrierSide D c) :
    D.orientationStabilizerIndex=
      2^(actualPattern D c (legitimateExterior D M g hConnected hEuler hLarge c hc) lab).selfPairs := by
  have hp: (actualPattern D c (legitimateExterior D M g hConnected hEuler hLarge c hc) lab).selfPairs=
      (selfEdges D c).card:=
    selfPairs_eq D c lab (lab_exterior D c
      (legitimateExterior D M g hConnected hEuler hLarge c hc) lab)
  rw [hp]
  exact WP.V5.CarrierRootAut.orientationIndex_eq_self_power D c lab hc.1 hConnected g hEuler
    (legitimate_strong_root_threshold D M g hLarge c hc)

end WP.V5.ActualSlots
