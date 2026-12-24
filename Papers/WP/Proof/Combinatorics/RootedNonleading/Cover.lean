import Papers.WP.Proof.Combinatorics.RootedNonleading.Weighted
import Papers.WP.Proof.Combinatorics.RootedBounds.Cover
import Papers.WP.Proof.Combinatorics.ProfileNonleading.Cover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedNonleading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.RootedBounds
variable {r q : ℕ}

/-- ALL nonleading original Euler genus allocations lie in a constructed
nonleading stable profile. Leading exclusion follows from the already
proved original count invariance, not a desired class-exclusion premise. -/
theorem nonleading_genus_profile_cover (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ) (g : ℕ)
    (hd : genusDeficit r q U h<g) (a : Fin q → ℕ)
    (ha : a∈nonleadingGenusFamily S U h (g:=g)) :
    ∃ p∈nonleadingProfiles S U h, a∈profileFamily S U h g p := by
  have has := (Finset.mem_filter.mp ha)
  obtain ⟨p,hp,hap⟩ := complete_genus_stable_profile_cover S hS U hU h g hd a has.1
  have hv : ProfileIndex.Valid S U p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hspec := (profileGenusFamily_exact S hS U h g _ (actualProfileAllocations_sum S U p.order _) a).mp hap
  have hnon : ¬Leading S U h p := by
    intro hlead
    exact has.2 ((leading_iff_original S hS U hU h a p hv _ hspec.2.2).mp hlead)
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,hnon⟩,hap⟩

/-- Complete original nonleading joint kernel is bounded by the FIXED
finite sum of nonleading stable-profile kernels, with no g-dependent class
count and no choice of geometric root convention. -/
theorem nonleading_kernel_le_profiles
    {P : PsiTheory} (G : WeilPeterssonGeometry P) (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ) (g n : ℕ)
    (hd : genusDeficit r q U h<g) (x : Fin r → ℝ) :
    nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n) ≤
      ∑ p : nonleadingProfiles S U h,
        profileKernel P G S U h d g n (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x := by
  have hn (a : Fin q → ℕ) : 0 ≤ rootCuspKernel P G S U d a n x := by
    apply Finset.sum_nonneg
    intro sigma _
    split_ifs
    · unfold MulticurveCutData.volumeProduct
      exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    · exact le_rfl
  unfold nonleadingKernel
  calc
    _ ≤ ∑ a∈nonleadingGenusFamily S U h (g:=g), ∑ p∈nonleadingProfiles S U h,
        if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨p,hp,hap⟩ := nonleading_genus_profile_cover S hS U hU h g hd a ha
      have hb := Finset.single_le_sum (f:=fun p =>
        if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0)
        (fun p _ => by split_ifs;exact hn a;exact le_rfl) hp
      simpa only [ite_eq_left hap] using hb
    _ = ∑ p∈nonleadingProfiles S U h, ∑ a∈nonleadingGenusFamily S U h (g:=g),
        if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0 := Finset.sum_comm
    _ ≤ ∑ p∈nonleadingProfiles S U h,
        profileKernel P G S U h d g n (actualProfileAllocations S U p.order (g-genusDeficit r q U h)) x := by
      apply Finset.sum_le_sum
      intro p _
      rw [←Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha;exact (Finset.mem_filter.mp ha).2
      · intro a _ _;exact hn a
    _ = _ := (Finset.sum_coe_sort (nonleadingProfiles S U h) _).symm

end WP.V5.Stage1.RootedNonleading
