import Papers.WP.Proof.Combinatorics.RootedNonleading.Weighted

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedLeading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.CarrierCut

/-- The literal original leading equality conditions force the ORIGINAL
vertex/edge tree count. Selected roots and all edge labels are unchanged. -/
theorem original_leading_components {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (hL : OriginalLeading S U h a) : q=r+1 := by
  obtain ⟨_,hv0,hw1,hsigma,hk⟩ := hL
  have hparts := actual_profile_counts S U a hU hS
  have hout := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  simp only [Finset.card_univ,Fintype.card_fin] at hout
  have he := carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
  omega

/-- Source leading original allocations have a SINGLE genus-g exterior
root and all other ORIGINAL genera zero. This follows from original
Euler/root/cap data; it is not an assumed planar-orbit interface field. -/
theorem original_leading_genus_root {r q g : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ)
    (hr : ∀ i∈U, a i=h i) (hEuler : (∑ i, a i)+r+1=g+q)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (hL : OriginalLeading S U h a) :
    ∃ root : Fin q, root∈stableOutside S U a ∧ a root=g ∧ ∀ i, i≠root → a i=0 := by
  have hcomp := original_leading_components S hS U hU h a hCover hL
  obtain ⟨hgen,_,hw1,_,_⟩ := hL
  obtain ⟨root,hrootSet⟩ := Finset.card_eq_one.mp hw1
  have hrootMem : root∈stableOutside S U a := by rw [hrootSet];exact Finset.mem_singleton_self root
  have hzero : ∀ i, i≠root → a i=0 := by
    intro i hir
    by_cases hi : i∈U
    · have hb : h i ≤ ∑ i∈U, h i := Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) hi
      rw [hr i hi]
      omega
    · have hiOut : i∈outsideVertices (baseCut S a) U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      have hclass : i∈(CutClassified.degreeOneCaps (baseCut S a) U ∪ CutClassified.degreeTwoCaps (baseCut S a) U) ∪
          CutClassified.stableVertices (baseCut S a) U := by
        rw [CutClassified.outside_partition (baseCut S a) U hU hS]
        exact hiOut
      rcases Finset.mem_union.mp hclass with hc|hs
      · rcases Finset.mem_union.mp hc with h1|h2
        · exact (Finset.mem_filter.mp h1).2.1
        · exact (Finset.mem_filter.mp h2).2.1
      · change i∈stableOutside S U a at hs
        rw [hrootSet] at hs
        exact (hir (Finset.mem_singleton.mp hs)).elim
  have hsum : (∑ i, a i)=a root := by
    apply Finset.sum_eq_single root
    · intro i _ hi;exact hzero i hi
    · intro hn;exact (hn (Finset.mem_univ root)).elim
  refine ⟨root,hrootMem,?_,hzero⟩
  omega

end WP.V5.Stage1.RootedLeading
