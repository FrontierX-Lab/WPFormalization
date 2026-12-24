import Papers.WP.Proof.Combinatorics.SphereProfileClassification.Euler
import Papers.WP.Proof.Combinatorics.ProfilePower.Budget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical
namespace WP.V5.SphereProfile
open WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ProfilePower WP.V5.Stage1.CarrierCut WP.V5.Stage1.ActualBoundaryGraph

/-- The actual zero-genus profile of an original sphere cut with one or
two selected roots has NO stable exterior component. Its degree-two caps
and internal seams satisfy the exact original budget. -/
theorem actual_sphere_profile_counts {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=1∨U.card=2)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (hEuler:r+1=q):
 let p:=actualProfileIndex S U (fun _=>0) (Finset.card_pos.mp (by omega)) hS
 p.stable=0 ∧p.two+(S.emptyCuspData.internalEdges U).card+1=U.card:=by
 let hU:U.Nonempty:=Finset.card_pos.mp (by omega)
 let p:=actualProfileIndex S U (fun _=>0) hU hS
 change p.stable=0 ∧p.two+(S.emptyCuspData.internalEdges U).card+1=U.card
 have hp:ProfileIndex.Valid S U p:=actualProfileIndex_valid S U (fun _=>0) hU hS
 have hA:=actualProfileIndex_allocation S hS U hU (fun _=>0) (fun _=>0) 0
  (fun _ _=>rfl) (by simpa only [Finset.sum_const_zero,zero_add] using hEuler)
 rw [Nat.zero_sub] at hA
 change outsideGenus U (fun _=>0)∈actualProfileAllocations S U p.order 0 at hA
 have hPr:=(actualProfileAllocations_exact S U p.order 0 _).mp hA
 have hThree:∀i:Fin p.stable,3 ≤ stableDegreesOf S U p.order i:=by
  intro i
  have hh:=hPr.2.2 i
  change Stable 0 (stableDegreesOf S U p.order i) at hh
  unfold Stable at hh
  omega
 have hMin:3*p.stable≤∑i,stableDegreesOf S U p.order i:=by
  have hh:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>hThree i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] using hh
 have hSlots:=source_slots S U p.order hp hCover
 have hCount:=source_component_count U p.order
 have hEdges:=carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
 have hw:p.stable=0:=by omega
 have hSum:(∑i,stableDegreesOf S U p.order i)=0:=by
  apply Finset.sum_eq_zero
  intro i _
  have hi:=i.isLt
  omega
 exact ⟨hw,by omega⟩

/-- Exactly the three source sphere configurations survive the actual
Euler/slot data: K1 endpoints, one K2 endpoint, or one internal seam.
This is derived from the ORIGINAL graph; no classification field is used. -/
theorem actual_sphere_profile_three_cases {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=1∨U.card=2)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (hEuler:r+1=q):
 let p:=actualProfileIndex S U (fun _=>0) (Finset.card_pos.mp (by omega)) hS
 p.stable=0 ∧
 ((U.card=1∧p.two=0∧(S.emptyCuspData.internalEdges U).card=0)∨
  (U.card=2∧p.two=1∧(S.emptyCuspData.internalEdges U).card=0)∨
  (U.card=2∧p.two=0∧(S.emptyCuspData.internalEdges U).card=1)):=by
 have hh:=actual_sphere_profile_counts S hS U hc hCover hEuler
 dsimp only at hh ⊢
 exact ⟨hh.1,by omega⟩

end WP.V5.SphereProfile
