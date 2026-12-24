import Papers.WP.Proof.Local.CutMatchingMultiplicity.Star
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity

/-! Complete edge-labelled connected cut automorphisms retain all vertex
exchanges. Their full flip shadow is injective without choosing a fixed root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators
namespace WP.V5.ConnectedIndex
open WP.External WP.V5.CutMatching WP.V5.Stage1.CarrierCut
variable {n r:ℕ}(D:MulticurveCutData n r)(hc:D.ConnectedWithin Finset.univ)

include hc in
/-- Positive-edge connected graphs have no isolated vertices. -/
theorem every_vertex_incident (hr:0<r)(v:Fin D.components) :
 ∃e:Fin r,∃s:Fin 2,D.edgeVertex (e,s)=v := by
 let e0:Fin r:=⟨0,hr⟩
 let c:=D.edgeVertex (e0,0)
 by_cases hv:v=c
 · exact ⟨e0,0,hv.symm⟩
 · have hp:=hc.2 c (Finset.mem_univ c) v (Finset.mem_univ v)
   rcases hp.cases_tail with hv'|⟨_u,_hpath,ha⟩
   · exact False.elim (hv hv')
   · obtain ⟨_,_,e,h|h⟩:=ha
     · exact ⟨e,1,h.2⟩
     · exact ⟨e,0,h.2⟩

include hc in
/-- Every complete connected cut automorphism is determined by its FULL
edge flip vector. This retains, rather than forbids, root exchanges.
The zero-edge single-vertex case is included by connectedness. -/
theorem automorphism_flip_injective :
 Function.Injective (fun I:D.Isomorphism D=>I.flip) := by
 intro I J hf
 change I.flip=J.flip at hf
 apply isomorphism_ext I J _ hf
 apply Equiv.ext
 intro v
 by_cases hr:0<r
 · obtain ⟨e,s,he⟩:=every_vertex_incident D hc hr v
   rw [←he,I.edge_eq,J.edge_eq,hf]
 · have hcomp:=connected_components_le D hc
   have hi:((I.vertexEquiv v).val)<D.components:=(I.vertexEquiv v).isLt
   have hj:((J.vertexEquiv v).val)<D.components:=(J.vertexEquiv v).isLt
   apply Fin.ext
   omega

/-- The exact whole group, including all possible vertex exchanges, is
in bijection with the EXISTING full FlipPreserves subtype. -/
def connectedAutFlipEquiv : (D.Isomorphism D)≃{b:Fin r→Bool //D.FlipPreserves b} where
 toFun I:=⟨I.flip,⟨I.vertexEquiv,I.genus_eq,I.cusp_eq,I.edge_eq⟩⟩
 invFun:=isomorphismOfFlip D
 left_inv _I:=automorphism_flip_injective D hc rfl
 right_inv _b:=Subtype.ext rfl

include hc in
/-- No large-genus, star, exterior or root-fixing hypothesis is needed
for the FULL matching/index identity on a connected cut descriptor. -/
theorem connected_matching_card (E:MulticurveCutData n r)(I:E.Isomorphism D) :
 Nat.card (E.Isomorphism D)=D.orientationStabilizerIndex :=
 Nat.card_congr ((matchingAutEquiv I).trans (connectedAutFlipEquiv D hc))

end WP.V5.ConnectedIndex
