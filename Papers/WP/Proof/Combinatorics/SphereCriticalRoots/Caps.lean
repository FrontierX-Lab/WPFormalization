import Papers.WP.Proof.Combinatorics.SphereProfileClassification.Critical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical
namespace WP.V5.SphereRoots
open WP WP.External WP.Critical WP.V5.Stage1
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfilePower
open WP.V5.SphereProfile

lemma capSet_parent_erase {r q:ℕ}(S:CutSkeleton r q)(U:Finset (Fin q))(root:Fin q)(t:ℕ):
 capSet S U (parentGenus root 1) t=(capSet S U (fun _=>0) t).erase root:=by
 ext i
 by_cases hi:i=root
 · simp [capSet,parentGenus,hi]
 · simp [capSet,parentGenus,hi]

lemma twoCaps_parent_erase {r q:ℕ}(S:CutSkeleton r q)(U:Finset (Fin q))(root:Fin q):
 twoCaps S U (parentGenus root 1)=(twoCaps S U (fun _=>0)).erase root:=by
 rw [twoCaps_eq_capSet,twoCaps_eq_capSet,capSet_parent_erase]

/-- Actual sphere Euler and source root count force every original
exterior vertex to have at most two physical slots. -/
theorem sphere_outside_degree_le_two {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=1∨U.card=2)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (hEuler:r+1=q)(i:Fin q)(hi:i∉U):S.degree i≤2:=by
 have hw:=(actual_sphere_profile_counts S hS U hc hCover hEuler).1
 change (stableOutside S U (fun _=>0)).card=0 at hw
 have hEmpty:=Finset.card_eq_zero.mp hw
 by_contra hn
 have hm:i∈stableOutside S U (fun _=>0):=by
  unfold stableOutside baseCut CutClassified.stableVertices CutSkeleton.cutData
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,?_⟩
  change Stable 0 (slotCount S.emptyCuspData i)
  rw [←degree_eq_slotCount S i]
  unfold Stable
  omega
 rw [hEmpty] at hm
 exact Finset.notMem_empty i hm

/-- Giving one named original exterior vertex positive genus makes it
exactly the stable outside set when all original sphere degrees are <=2. -/
theorem stable_parent_singleton {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hU:U.Nonempty)(root:Fin q)(hRoot:root∉U)
 (hDegree:∀i:Fin q,i∉U→S.degree i≤2):
 stableOutside S U (parentGenus root 1)={root}:=by
 ext i
 unfold stableOutside baseCut CutClassified.stableVertices CutSkeleton.cutData
 rw [Finset.mem_filter,Finset.mem_singleton]
 change (i∈Finset.univ\U∧Stable (parentGenus root 1 i) (slotCount S.emptyCuspData i))↔i=root
 rw [←degree_eq_slotCount S i]
 by_cases hi:i=root
 · subst i
   have hPos:=outside_slot_positive S.emptyCuspData U hU hS root
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hRoot⟩)
   rw [←degree_eq_slotCount S root] at hPos
   simp only [parentGenus,ite_true,iff_true]
   exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hRoot⟩,by unfold Stable;omega⟩
 · constructor
   · rintro ⟨ho,hs⟩
     have hd:=hDegree i (Finset.mem_sdiff.mp ho).2
     simp only [parentGenus,ite_eq_right hi] at hs
     unfold Stable at hs
     omega
   · exact fun hh=>False.elim (hi hh)

end WP.V5.SphereRoots
