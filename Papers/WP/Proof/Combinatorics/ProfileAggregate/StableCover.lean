import Papers.WP.Proof.Combinatorics.ProfileAggregate.Exponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.ProfileAggregate
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.ClassifiedCoefficient
variable {r q : ℕ}

/-- No-stable profiles have no actual genus allocation at positive outside
Euler genus. The source case is proved rather than excluded by a premise. -/
lemma actualProfileAllocations_empty_of_no_stable {b w : ℕ}
    (S : CutSkeleton r q) (U : Finset (Fin q)) (e : Fin (Finset.univ\U).card ≃ Fin (b+w))
    (hw : w=0) (N : ℕ) (hN : 0<N) : actualProfileAllocations S U e N=∅ := by
  subst w
  unfold actualProfileAllocations reindexedAllocations joinedAllocations
  rw [zero_stable_allocations N hN]
  simp only [Finset.image_empty]

lemma indexedProfileOrbits_empty_of_no_stable
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,wv} G} (T : MulticurveTopology.{u,v,wv,z} G H)
    {g n : ℕ} (S : CutSkeleton r q)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) (p : ProfileIndex (Finset.univ\U).card)
    (hd : genusDeficit r q U h<g) (hw : p.stable=0) : indexedProfileOrbits T S F U h d p=∅ := by
  unfold indexedProfileOrbits
  rw [actualProfileAllocations_empty_of_no_stable S U p.order hw _ (Nat.sub_pos_of_lt hd)]
  simp only [profileOrbits,Finset.notMem_empty,and_false,Finset.filter_false]

/-- The TRUE full fixed-root orbit sum is dominated by the FIXED finite
stable-profile list. The no-stable branch vanishes by its actual allocations;
no large-genus stable-witness field or g-dependent class count is assumed. -/
theorem actual_orbit_sum_le_stable_profiles
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,wv} G} (T : MulticurveTopology.{u,v,wv,z} G H)
    {g n : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (hd : genusDeficit r q U h<g) (x : Fin r → ℝ) :
    (∑ o∈rootFixedOrbits T S F U h d, (T.cut o.val).volumeProduct G x)≤
      ∑ p : stableProfiles S U, ∑ o∈indexedProfileOrbits T S F U h d p.val, (T.cut o.val).volumeProduct G x := by
  have he : (∑ p∈validProfiles S U, ∑ o∈indexedProfileOrbits T S F U h d p, (T.cut o.val).volumeProduct G x)=
      ∑ p∈stableProfiles S U, ∑ o∈indexedProfileOrbits T S F U h d p, (T.cut o.val).volumeProduct G x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hw : p.stable=0 := by
      have hn : ¬1≤p.stable := fun hh => hnot (Finset.mem_filter.mpr ⟨hp,hh⟩)
      omega
    rw [indexedProfileOrbits_empty_of_no_stable T S F U h d p hd hw,Finset.sum_empty]
  have hb := actual_orbit_sum_le_profiles T S hS F U hU h d x
  rw [he] at hb
  rw [Finset.sum_coe_sort (stableProfiles S U)
    (fun p => ∑ o∈indexedProfileOrbits T S F U h d p, (T.cut o.val).volumeProduct G x)]
  exact hb

end WP.V5.Stage1.ProfileAggregate
