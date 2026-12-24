import Papers.WP.Proof.Combinatorics.RootedNonleading.Cover

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical
namespace WP.V5.FixedComplete
open WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.RootedBounds
open WP.V5.Stage1.RootedNonleading
variable {r q:ℕ}

/-- The finite original nonleading profile list includes w=0. Its size is
independent of the parent genus and number of labelled cusps. -/
def allNonleadingProfiles (S:CutSkeleton r q)(U:Finset (Fin q))(h:Fin q→ℕ):
 Finset (ProfileIndex (Finset.univ\U).card):=
 (validProfiles S U).filter (fun p=>¬Leading S U h p)

/-- Every actual nonleading original allocation has a genuine profile,
including the Euler-boundary case g=genusDeficit and no stable exterior. -/
theorem actual_nonleading_all_profile_cover (S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hU:U.Nonempty)(h:Fin q→ℕ)(g:ℕ)(a:Fin q→ℕ)
 (ha:a∈nonleadingGenusFamily S U h (g:=g)):
 ∃p∈allNonleadingProfiles S U h,a∈profileFamily S U h g p:=by
 have has:=Finset.mem_filter.mp ha
 have hdata:=(completeGenusFamily_exact S hS U h g a).mp has.1
 let p:=actualProfileIndex S U a hU hS
 have hp:p∈validProfiles S U:=actualProfileIndex_mem S U a hU hS
 have hap:a∈profileFamily S U h g p:=
  actual_full_genus_profile_mem S hS U hU h a g hdata.1 hdata.2
 have hv:ProfileIndex.Valid S U p:=(Finset.mem_filter.mp hp).2
 have hspec:=(profileGenusFamily_exact S hS U h g _ (actualProfileAllocations_sum S U p.order _) a).mp hap
 have hNon:¬Leading S U h p:=by
  intro hLead
  exact has.2 ((leading_iff_original S hS U hU h a p hv _ hspec.2.2).mp hLead)
 exact ⟨p,Finset.mem_filter.mpr ⟨hp,hNon⟩,hap⟩

/-- The complete original nonleading kernel is bounded by a finite sum
of genuine profiles at EVERY parent genus, without g>genusDeficit. -/
theorem actual_nonleading_kernel_le_all_profiles {P:PsiTheory}(G:WeilPeterssonGeometry P)
 (S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)
 (h d:Fin q→ℕ)(g n:ℕ)(x:Fin r→ℝ):
 nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n)≤
  ∑p:allNonleadingProfiles S U h,
   profileKernel P G S U h d g n (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x:=by
 have hn (a:Fin q→ℕ):0≤rootCuspKernel P G S U d a n x:=by
  apply Finset.sum_nonneg
  intro sigma _
  split_ifs
  · unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  · exact le_rfl
 unfold nonleadingKernel
 calc
  _≤∑a∈nonleadingGenusFamily S U h (g:=g),∑p∈allNonleadingProfiles S U h,
    if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0:=by
   apply Finset.sum_le_sum
   intro a ha
   obtain ⟨p,hp,hap⟩:=actual_nonleading_all_profile_cover S hS U hU h g a ha
   have hb:=Finset.single_le_sum (f:=fun p=>
    if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0)
    (fun p _=>by split_ifs;exact hn a;exact le_rfl) hp
   simpa only [ite_eq_left hap] using hb
  _=∑p∈allNonleadingProfiles S U h,∑a∈nonleadingGenusFamily S U h (g:=g),
    if a∈profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0:=Finset.sum_comm
  _≤∑p∈allNonleadingProfiles S U h,
   profileKernel P G S U h d g n (actualProfileAllocations S U p.order (g-genusDeficit r q U h)) x:=by
   apply Finset.sum_le_sum
   intro p _
   rw [←Finset.sum_filter]
   apply Finset.sum_le_sum_of_subset_of_nonneg
   · intro a ha
     exact (Finset.mem_filter.mp ha).2
   · intro a _ _
     exact hn a
  _=_:=(Finset.sum_coe_sort (allNonleadingProfiles S U h) _).symm

end WP.V5.FixedComplete
