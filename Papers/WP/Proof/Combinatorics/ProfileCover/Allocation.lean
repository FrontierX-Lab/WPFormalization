import Papers.WP.Proof.Combinatorics.ProfileCover.Ordering

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.ProfileCover
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
variable {r q : ℕ}

/-- The actual ORIGINAL genus vector automatically belongs to its complete
source profile. Original root equalities and Euler are the only genus data;
no allocation membership, bound or classification conclusion is assumed. -/
theorem actual_genus_profile_mem (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ) (g : ℕ)
    (hr : ∀ i∈U, a i=h i) (he : (∑ i, a i)+r+1=g+q) :
    outsideGenus U a∈actualProfileAllocations S U (actualOrder S U a hU hS) (g-genusDeficit r q U h) := by
  apply (actualProfileAllocations_exact S U (actualOrder S U a hU hS) _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [actualOrder_sortedGenus]
    exact CutClassified.sorted_caps_genus_zero (baseCut S a) U hU hS i
  · have hs := sum_assemble U h (outsideGenus U a)
    have hrec : assemble U h (outsideGenus U a)=a := assemble_recover U h a hr
    rw [hrec] at hs
    have hd := deficit_le_of_euler S hS U h a hr he
    have hb := genusDeficit_balance S hS U h
    omega
  · intro i
    rw [actualOrder_sortedGenus,actualOrder_stableDegrees]
    exact CutClassified.sorted_stable (baseCut S a) U hU hS i

/-- The original full genus vector belongs to the actual restricted Euler
family as well; this is not only a normalized numerical model membership. -/
theorem actual_full_genus_profile_mem (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ) (g : ℕ)
    (hr : ∀ i∈U, a i=h i) (he : (∑ i, a i)+r+1=g+q) :
    a∈profileGenusFamily r U h g (actualProfileAllocations S U (actualOrder S U a hU hS) (g-genusDeficit r q U h)) := by
  apply (profileGenusFamily_exact S hS U h g _
    (actualProfileAllocations_sum S U (actualOrder S U a hU hS) _) a).mpr
  exact ⟨hr,he,actual_genus_profile_mem S hS U hU h a g hr he⟩

lemma actual_profile_counts (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (hU : U.Nonempty) (hS : S.Connected) :
    (oneCaps S U a).card+(twoCaps S U a).card+(stableOutside S U a).card=(Finset.univ\U).card := by
  have he := Fintype.card_congr (actualOrder S U a hU hS)
  exact (show (Finset.univ\U).card=(oneCaps S U a).card+(twoCaps S U a).card+(stableOutside S U a).card from
    by simpa only [Fintype.card_fin] using he).symm

end WP.V5.Stage1.ProfileCover
