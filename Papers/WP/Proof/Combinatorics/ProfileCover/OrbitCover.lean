import Papers.WP.Proof.Combinatorics.ProfileCover.Finite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.ProfileCover
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,wv} G} (T : MulticurveTopology.{u,v,wv,z} G H)
  {r q g n : ℕ} (S : CutSkeleton r q)

def rootFixedOrbits (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)) :=
  F.filter (fun o => (∀ i∈U, (CutGraphOrbits.allocation T S o).1 i=h i) ∧
    (∀ i∈U, cutCuspHistogram (CutGraphOrbits.allocation T S o).2 i=d i))

def indexedProfileOrbits (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) (p : ProfileIndex (Finset.univ\U).card) :
    Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)) :=
  profileOrbits T S F U h d (actualProfileAllocations S U p.order (g-genusDeficit r q U h))

/-- Every ORIGINAL orbit of the fixed root type lies in an ACTUALLY
constructed valid source profile from one genus-independent finite list.
There is no classification existence or membership result premise. -/
theorem actual_orbit_profile_cover (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (o : CutGraphOrbits.Orbits T S (g:=g) (n:=n)) (ho : o∈rootFixedOrbits T S F U h d) :
    ∃ p∈validProfiles S U, o∈indexedProfileOrbits T S F U h d p := by
  obtain ⟨hoF,hr,hc⟩ := Finset.mem_filter.mp ho
  let a := (CutGraphOrbits.allocation T S o).1
  refine ⟨actualProfileIndex S U a hU hS,actualProfileIndex_mem S U a hU hS,?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨hoF,hr,hc,actualProfileIndex_allocation S hS U hU h a g hr (CutGraphOrbits.allocation_euler T S o)⟩

lemma indexedProfileOrbits_sub_root
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) (p : ProfileIndex (Finset.univ\U).card) :
    indexedProfileOrbits T S F U h d p⊆rootFixedOrbits T S F U h d := by
  intro o ho
  obtain ⟨hoF,hr,hc,_ha⟩ := Finset.mem_filter.mp ho
  exact Finset.mem_filter.mpr ⟨hoF,hr,hc⟩

/-- Complete actual original orbit volume sum is controlled by a FIXED
finite sum of actual source-profile orbit sums. The list depends only on
S/U outside.card, never on g,n; no g-dependent poolcard factor occurs. -/
theorem actual_orbit_sum_le_profiles (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ) (x : Fin r → ℝ) :
    (∑ o∈rootFixedOrbits T S F U h d, (T.cut o.val).volumeProduct G x)≤
      ∑ p∈validProfiles S U, ∑ o∈indexedProfileOrbits T S F U h d p, (T.cut o.val).volumeProduct G x := by
  have hn (o : CutGraphOrbits.Orbits T S (g:=g) (n:=n)) : 0≤(T.cut o.val).volumeProduct G x := by
    unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  calc
    _ ≤ ∑ o∈rootFixedOrbits T S F U h d, ∑ p∈validProfiles S U,
        if o∈indexedProfileOrbits T S F U h d p then (T.cut o.val).volumeProduct G x else 0 := by
      apply Finset.sum_le_sum
      intro o ho
      obtain ⟨p,hp,hop⟩ := actual_orbit_profile_cover T S hS F U hU h d o ho
      have hb := Finset.single_le_sum (f:=fun p =>
        if o∈indexedProfileOrbits T S F U h d p then (T.cut o.val).volumeProduct G x else 0)
        (fun p _ => by split_ifs;exact hn o;exact le_rfl) hp
      simpa only [ite_eq_left hop] using hb
    _ = ∑ p∈validProfiles S U, ∑ o∈rootFixedOrbits T S F U h d,
        if o∈indexedProfileOrbits T S F U h d p then (T.cut o.val).volumeProduct G x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [←Finset.sum_filter]
      have he : (rootFixedOrbits T S F U h d).filter (fun o => o∈indexedProfileOrbits T S F U h d p)=
          indexedProfileOrbits T S F U h d p := by
        ext o
        constructor
        · intro ho
          exact (Finset.mem_filter.mp ho).2
        · intro ho
          exact Finset.mem_filter.mpr ⟨indexedProfileOrbits_sub_root T S F U h d p ho,ho⟩
      rw [he]

end WP.V5.Stage1.ProfileCover
