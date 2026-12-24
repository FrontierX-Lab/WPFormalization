import Papers.WP.Proof.Combinatorics.RootedClasses.Source
import Papers.WP.Proof.Combinatorics.ProfileAggregate.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedBounds
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileAggregate
variable {r q : ℕ}

/-- Actual original genus family for one finite source profile, with all
original selected-root labels retained. -/
def profileFamily (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (g : ℕ) (p : ProfileIndex (Finset.univ\U).card) : Finset (Fin q → ℕ) :=
  profileGenusFamily r U h g (actualProfileAllocations S U p.order (g-genusDeficit r q U h))

lemma profileFamily_sub_complete (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ) (p : ProfileIndex (Finset.univ\U).card) :
    profileFamily S U h g p ⊆ completeGenusFamily r U h g := by
  intro a ha
  have he := (profileGenusFamily_exact S hS U h g _ (actualProfileAllocations_sum S U p.order _) a).mp ha
  exact (completeGenusFamily_exact S hS U h g a).mpr ⟨he.1,he.2.1⟩

lemma profileFamily_empty_of_no_stable (S : CutSkeleton r q)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ) (p : ProfileIndex (Finset.univ\U).card)
    (hd : genusDeficit r q U h<g) (hw : p.stable=0) : profileFamily S U h g p=∅ := by
  unfold profileFamily
  rw [actualProfileAllocations_empty_of_no_stable S U p.order hw _ (Nat.sub_pos_of_lt hd)]
  unfold profileGenusFamily
  split_ifs <;> simp only [Finset.image_empty]

/-- ALL original Euler allocations have an actually constructed stable
source profile at g>d. The finite list is independent of g,n, and no
classification witness or exterior genus sorting is a premise. -/
theorem complete_genus_stable_profile_cover (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ) (g : ℕ)
    (hd : genusDeficit r q U h<g) (a : Fin q → ℕ)
    (ha : a∈completeGenusFamily r U h g) :
    ∃ p∈stableProfiles S U, a∈profileFamily S U h g p := by
  have hs := (completeGenusFamily_exact S hS U h g a).mp ha
  let p := actualProfileIndex S U a hU hS
  have hp : p∈validProfiles S U := actualProfileIndex_mem S U a hU hS
  have hpa : a∈profileFamily S U h g p :=
    actual_full_genus_profile_mem S hS U hU h a g hs.1 hs.2
  have hw : 1 ≤ p.stable := by
    by_contra hn
    have hz : p.stable=0 := by omega
    rw [profileFamily_empty_of_no_stable S U h g p hd hz] at hpa
    exact Finset.notMem_empty _ hpa
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,hw⟩,hpa⟩

/-- The COMPLETE original joint genus/cusp kernel is dominated by the fixed
finite sum of real stable-profile kernels. No arbitrary class realization
or genus-dependent pool cardinality enters this implication. -/
theorem joint_kernel_le_stable_profiles
    {P : PsiTheory} (G : WeilPeterssonGeometry P) (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ) (g n : ℕ)
    (hd : genusDeficit r q U h<g) (x : Fin r → ℝ) :
    jointKernel P G S U h d g n x ≤
      ∑ p : stableProfiles S U,
        profileKernel P G S U h d g n (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x := by
  have hn (a : Fin q → ℕ) : 0 ≤ rootCuspKernel P G S U d a n x := by
    apply Finset.sum_nonneg
    intro sigma _
    split_ifs
    · unfold MulticurveCutData.volumeProduct
      exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    · exact le_rfl
  unfold jointKernel
  calc
    _ ≤ ∑ a∈completeGenusFamily r U h g, ∑ p∈stableProfiles S U,
        if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨p,hp,hap⟩ := complete_genus_stable_profile_cover S hS U hU h g hd a ha
      have hb := Finset.single_le_sum (f:=fun p =>
        if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0)
        (fun p _ => by split_ifs;exact hn a;exact le_rfl) hp
      simpa only [ite_eq_left hap] using hb
    _ = ∑ p∈stableProfiles S U, ∑ a∈completeGenusFamily r U h g,
        if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0 := Finset.sum_comm
    _ = ∑ p∈stableProfiles S U,
        profileKernel P G S U h d g n (actualProfileAllocations S U p.order (g-genusDeficit r q U h)) x := by
      apply Finset.sum_congr rfl
      intro p _
      rw [←Finset.sum_filter]
      have he : (completeGenusFamily r U h g).filter (fun a => a∈profileFamily S U h g p)=profileFamily S U h g p := by
        ext a
        constructor
        · intro ha;exact (Finset.mem_filter.mp ha).2
        · intro ha;exact Finset.mem_filter.mpr ⟨profileFamily_sub_complete S hS U h g p ha,ha⟩
      rw [he]
      rfl
    _ = _ := (Finset.sum_coe_sort (stableProfiles S U) _).symm

end WP.V5.Stage1.RootedBounds
