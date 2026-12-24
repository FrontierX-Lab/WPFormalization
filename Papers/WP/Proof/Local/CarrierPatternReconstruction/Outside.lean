import Papers.WP.Proof.Local.SourceSlotRealization.Recovery
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Inverse source records for the SAME rooted cut descriptor. Every
physical vertex/edge is retained; no alternate orbit is selected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)

def recovered : SlotPattern k := toSlotPattern D c lab hExterior

/-- External slots retain exactly the canonical actual opposite-vertex test. -/
theorem external_iff (i:Fin k) :
    i∈(recovered D c lab hExterior).externalSlots ↔ oppositeVertex D c lab i≠c :=
  CutSlot.mem_externalSlots D c lab hExterior i

/-- Reuse connected actual vertex completeness, with no new completeness field. -/
theorem every_outer_vertex
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (v:Fin D.components) (hv:v≠c) : ∃i:Fin k,oppositeVertex D c lab i=v :=
  CutSlot.outside_slot_exists D c lab hStar hConnected v hv

theorem outsideVertices_eq
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    outsideVertices D c lab=Finset.univ.erase c :=
  CutSlot.outsideVertices_eq D c lab hStar hConnected
end WP.V5.CarrierRecords
