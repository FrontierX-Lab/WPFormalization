import Papers.WP.Proof.Combinatorics.SphereCriticalRoots.Caps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
open scoped BigOperators Classical
namespace WP.V5.SphereRoots
open WP WP.External WP.Critical WP.V5.Stage1
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfilePower
open WP.V5.Stage1.LeadingCompact WP.V5.SphereProfile

/-- Exact critical-root membership on an ACTUAL sphere graph: the named
original vertex is outside, has c physical slots and there is no internal
seam. These are derived finite-incidence conditions, not a new root selector. -/
theorem sphere_critical_candidate_iff {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=1∨U.card=2)(h:Fin q→ℕ)
 (hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)(root:Fin q):
 root∈leadingCandidates S U h↔
  root∉U∧S.degree root=U.card∧(S.emptyCuspData.internalEdges U).card=0:=by
 have hU:U.Nonempty:=Finset.card_pos.mp (by omega)
 constructor
 · intro hr
   have hL:=(Finset.mem_filter.mp hr).2.2
   exact ⟨candidate_outside S U h root hr,candidate_root_degree S hS U hU h hCover root hr,hL.2.2.2.1⟩
 · rintro ⟨hOutside,hDegree,hSigma⟩
   have hBound:=sphere_outside_degree_le_two S hS U hc hCover hEuler
   have hStable:=stable_parent_singleton S hS U hU root hOutside hBound
   have hCounts:=actual_sphere_profile_counts S hS U hc hCover hEuler
   change (stableOutside S U (fun _=>0)).card=0∧
    (twoCaps S U (fun _=>0)).card+(S.emptyCuspData.internalEdges U).card+1=U.card at hCounts
   have hTwo:(twoCaps S U (parentGenus root 1)).card=0:=by
    rw [twoCaps_parent_erase]
    rcases hc with hOne|hTwo
    · have hz:(twoCaps S U (fun _=>0)).card=0:=by omega
      rw [Finset.card_eq_zero.mp hz,Finset.erase_empty,Finset.card_empty]
    · have hm:root∈twoCaps S U (fun _=>0):=by
       rw [twoCaps_eq_capSet]
       unfold capSet
       apply Finset.mem_filter.mpr
       refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hOutside⟩,rfl,?_⟩
       omega
      rw [Finset.card_erase_of_mem hm]
      omega
   let D:=baseCut S (parentGenus root 1)
   let v:Fin D.components:=root
   have hSet:CutClassified.stableVertices D U={v}:=hStable
   have hSum:(∑i,CutClassified.stableDegrees D U i)=slotCount D v:=by
    change (∑i,WP.V5.Stage1.CarrierFamily.dataOn D (CutClassified.stableVertices D U) (slotCount D) i)=_
    rw [WP.V5.Stage1.CarrierFamily.sum_dataOn,hSet,Finset.sum_singleton]
   have hs:=CutClassified.source_slots D U hU hS hCover
   rw [hSum] at hs
   have hd:slotCount D v=S.degree root:=by
    change slotCount S.emptyCuspData root=S.degree root
    exact (degree_eq_slotCount S root).symm
   change slotCount D v+(oneCaps S U (parentGenus root 1)).card+
    2*(twoCaps S U (parentGenus root 1)).card+2*(S.emptyCuspData.internalEdges U).card=
     carrierSlots S.emptyCuspData U at hs
   rw [hd,hDegree,hTwo,hSigma] at hs
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_univ _,hOutside,?_⟩
   unfold OriginalLeading
   refine ⟨Finset.sum_eq_zero (fun i hi=>hZero i hi),hTwo,?_,hSigma,by omega⟩
   rw [hStable,Finset.card_singleton]

/-- The exact ORIGINAL critical root set is the set of physical exterior
c-slot vertices; an internal seam gives the empty set. No multiplicity or
arbitrary chosen root is introduced. -/
theorem sphere_critical_candidates {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=1∨U.card=2)(h:Fin q→ℕ)
 (hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U):
 leadingCandidates S U h=
  if (S.emptyCuspData.internalEdges U).card=0 then
   (Finset.univ\U).filter (fun root=>S.degree root=U.card) else ∅:=by
 ext root
 rw [sphere_critical_candidate_iff S hS U hc h hZero hEuler hCover root]
 split_ifs with hSigma
 · simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,hSigma,and_true]
 · simp only [Finset.notMem_empty,iff_false]
   exact fun hh=>hSigma hh.2.2

/-- With one original selected root, EVERY exterior vertex supplies one
sphere endpoint, exactly once. -/
theorem sphere_one_root_candidates {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=1)(h:Fin q→ℕ)
 (hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U):
 leadingCandidates S U h=Finset.univ\U:=by
 have hCounts:=actual_sphere_profile_counts S hS U (Or.inl hc) hCover hEuler
 change (stableOutside S U (fun _=>0)).card=0∧
  (twoCaps S U (fun _=>0)).card+(S.emptyCuspData.internalEdges U).card+1=U.card at hCounts
 have hSigma:(S.emptyCuspData.internalEdges U).card=0:=by omega
 have hTwo:(twoCaps S U (fun _=>0)).card=0:=by omega
 rw [sphere_critical_candidates S hS U (Or.inl hc) h hZero hEuler hCover,ite_eq_left hSigma]
 apply Finset.filter_eq_self.mpr
 intro i hi
 have hOut: i∉U:=(Finset.mem_sdiff.mp hi).2
 have hPos:=outside_slot_positive S.emptyCuspData U (Finset.card_pos.mp (show 0<U.card by omega)) hS i hi
 rw [←degree_eq_slotCount S i] at hPos
 have hBound:=sphere_outside_degree_le_two S hS U (Or.inl hc) hCover hEuler i hOut
 have hNe:S.degree i≠2:=by
  intro hd
  have hm:i∈twoCaps S U (fun _=>0):=by
   rw [twoCaps_eq_capSet]
   exact Finset.mem_filter.mpr ⟨hi,rfl,hd⟩
  rw [Finset.card_eq_zero.mp hTwo] at hm
  exact Finset.notMem_empty i hm
 omega

/-- With two original selected roots and no internal seam, the critical
root is EXACTLY the unique physical degree-two exterior component. -/
theorem sphere_two_root_candidates {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=2)(h:Fin q→ℕ)
 (hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (hSigma:(S.emptyCuspData.internalEdges U).card=0):
 leadingCandidates S U h=twoCaps S U (fun _=>0)∧(leadingCandidates S U h).card=1:=by
 have hEq:leadingCandidates S U h=twoCaps S U (fun _=>0):=by
  rw [sphere_critical_candidates S hS U (Or.inr hc) h hZero hEuler hCover,ite_eq_left hSigma,
   twoCaps_eq_capSet]
  ext i
  simp only [capSet,Finset.mem_filter,hc,true_and]
 have hCounts:=actual_sphere_profile_counts S hS U (Or.inr hc) hCover hEuler
 change (stableOutside S U (fun _=>0)).card=0∧
  (twoCaps S U (fun _=>0)).card+(S.emptyCuspData.internalEdges U).card+1=U.card at hCounts
 exact ⟨hEq,by rw [hEq];omega⟩

end WP.V5.SphereRoots
