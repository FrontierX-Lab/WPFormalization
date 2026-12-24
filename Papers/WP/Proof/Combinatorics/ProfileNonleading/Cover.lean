import Papers.WP.Proof.Combinatorics.ProfileNonleading.Matching
import Papers.WP.Proof.Combinatorics.ProfileAggregate.StableCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.ProfileNonleading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileAggregate
variable {r q : ℕ}

def nonleadingProfiles (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) :
    Finset (ProfileIndex (Finset.univ\U).card) :=
  (stableProfiles S U).filter (fun p => ¬Leading S U h p)

/-- The original actual nonleading class sum is controlled by the FIXED
finite stable nonleading-profile list. Leading exclusions follow from the
proved original count invariance, not an assumed class partition result. -/
theorem actual_nonleading_sum_le_profiles
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,wv} G} (T : MulticurveTopology.{u,v,wv,z} G H)
    {g n : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (hd : genusDeficit r q U h<g) (x : Fin r → ℝ) :
    (∑ o∈nonleadingOrbits T S F U h d, (T.cut o.val).volumeProduct G x)≤
      ∑ p : nonleadingProfiles S U h,
        ∑ o∈indexedProfileOrbits T S (nonleadingOrbits T S F U h d) U h d p.val, (T.cut o.val).volumeProduct G x := by
  have hb := actual_orbit_sum_le_stable_profiles T S hS (nonleadingOrbits T S F U h d) U hU h d hd x
  rw [rootFixed_nonleadingOrbits] at hb
  rw [Finset.sum_coe_sort (stableProfiles S U)
    (fun p => ∑ o∈indexedProfileOrbits T S (nonleadingOrbits T S F U h d) U h d p, (T.cut o.val).volumeProduct G x)] at hb
  have he : (∑ p∈stableProfiles S U,
      ∑ o∈indexedProfileOrbits T S (nonleadingOrbits T S F U h d) U h d p, (T.cut o.val).volumeProduct G x)=
      ∑ p∈nonleadingProfiles S U h,
        ∑ o∈indexedProfileOrbits T S (nonleadingOrbits T S F U h d) U h d p, (T.cut o.val).volumeProduct G x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hL : Leading S U h p := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hp,hn⟩)
    have hv : ProfileIndex.Valid S U p :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [leading_profile_empty_on_nonleading T S hS F U hU h d p hv hL,Finset.sum_empty]
  rw [he] at hb
  rw [Finset.sum_coe_sort (nonleadingProfiles S U h)
    (fun p => ∑ o∈indexedProfileOrbits T S (nonleadingOrbits T S F U h d) U h d p, (T.cut o.val).volumeProduct G x)]
  exact hb

end WP.V5.Stage1.ProfileNonleading
