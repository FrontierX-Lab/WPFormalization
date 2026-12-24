import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Constructions

set_option autoImplicit false
open Set Topology
namespace WP.V5.Stage1.CylinderArea

/-- Connected components are genuinely closed RELATIVE to their original
carrier set. No ambient closedness or openness hypothesis is smuggled in. -/
theorem closure_connectedComponentIn_inter_subset
    {X:Type*} [TopologicalSpace X] (U:Set X) (x:X):
    closure (connectedComponentIn U x)∩U⊆connectedComponentIn U x:=by
  by_cases hx:x∈U
  · rw [connectedComponentIn_eq_image hx]
    intro p hp
    let q:U:=⟨p,hp.2⟩
    have hc:q∈closure (connectedComponent (⟨x,hx⟩:U)):=by
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hp.1
    have hclosed:IsClosed (connectedComponent (⟨x,hx⟩:U)):=isClosed_connectedComponent
    have hq:q∈connectedComponent (⟨x,hx⟩:U):=hclosed.closure_eq ▸ hc
    exact ⟨q,hq,rfl⟩
  · rw [connectedComponentIn_eq_empty hx,closure_empty,empty_inter]

end WP.V5.Stage1.CylinderArea
