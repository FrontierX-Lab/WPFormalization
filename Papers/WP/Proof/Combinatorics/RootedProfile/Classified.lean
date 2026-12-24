import Papers.WP.Proof.Combinatorics.RootedProfile.Physical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.RootedProfile
open WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.ActualBoundaryGraph
variable {r q b w : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q))
  (e : Fin (Finset.univ\U).card ≃ Fin (b+w))

/-- Complete source genus profile on the ORIGINAL outside vertices: first b
positions planar, remaining w stable before adding any original cusp labels. -/
def actualProfileAllocations (N : ℕ) : Finset (Fin (Finset.univ\U).card → ℕ) :=
  reindexedAllocations e (joinedAllocations b w N (stableDegreesOf S U e))

/-- Every natural genus vector with these original planar/stable constraints
is included; no upper-bound condition or allocation witness is an input. -/
theorem actualProfileAllocations_exact (N : ℕ) (a : Fin (Finset.univ\U).card → ℕ) :
    a∈actualProfileAllocations S U e N ↔
      (∀ i : Fin b, a (e.symm (Fin.castAdd w i))=0) ∧ (∑ j, a j)=N ∧
        ∀ i : Fin w, Stable (a (e.symm (Fin.natAdd b i))) (stableDegreesOf S U e i) := by
  constructor
  · intro ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hz,hs,hst⟩ := (joinedAllocations_exact b w N (stableDegreesOf S U e) k).mp hk
    refine ⟨?_,(Equiv.sum_comp e k).trans hs,?_⟩
    · intro i
      simpa only [pullbackGenus,e.apply_symm_apply] using hz i
    · intro i
      simpa only [pullbackGenus,e.apply_symm_apply] using hst i
  · rintro ⟨hz,hs,hst⟩
    let k : Fin (b+w) → ℕ := fun j => a (e.symm j)
    have hk : k∈joinedAllocations b w N (stableDegreesOf S U e) := by
      apply (joinedAllocations_exact b w N (stableDegreesOf S U e) k).mpr
      exact ⟨hz,(Equiv.sum_comp e.symm a).trans hs,hst⟩
    apply Finset.mem_image.mpr
    refine ⟨k,hk,?_⟩
    funext j
    exact congrArg a (e.symm_apply_apply j)

lemma actualProfileAllocations_sum (N : ℕ) (a : Fin (Finset.univ\U).card → ℕ)
    (ha : a∈actualProfileAllocations S U e N) : (∑ j, a j)=N :=
  ((actualProfileAllocations_exact S U e N a).mp ha).2.1

/-- Actual original physical degrees/slots are transported internally by e.
The source numerator is EXACTLY canonical classifiedGraphSeries, not a
supplied dominating function or an assumed physical-identification field. -/
theorem actual_classified_series (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (N : ℕ) (x : Fin r → ℝ) :
    allocatedBoundarySeries P G (outsideDegrees S U) (outsideLengths S U x)
      (actualProfileAllocations S U e N)=
        classifiedGraphSeries P G b w N (capDegreesOf S U e) (stableDegreesOf S U e)
          (capLengthsOf S U e x) (stableLengthsOf S U e x) := by
  rw [actualProfileAllocations,allocatedSeries_physical_transport P G e _ _ _ _ _
    (outside_joined_physical S U e x),joined_series_identification]

/-- The complete ORIGINAL cusp/genus WP kernel for a planar/stable profile
has the exact source classified coefficient ratio, same root factors and
inherited factorials. Impossible genus deficit remains explicitly zero. -/
theorem actual_classified_profile_parent_ratio
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (hS : S.Connected) (h d : Fin q → ℕ) (g n : ℕ) (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i)) (hN : (∑ i∈U, d i)≤n)
    (x : Fin r → ℝ) (hx : ∀ j, 0≤x j) :
    profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n=
      if genusDeficit r q U h≤g then
        ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
          rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (classifiedGraphSeries P G b w (g-genusDeficit r q U h) (capDegreesOf S U e) (stableDegreesOf S U e)
            (capLengthsOf S U e x) (stableLengthsOf S U e x))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  rw [profile_parent_ratio P G S hS U h d g n hn hParent hRoot _
    (actualProfileAllocations_sum S U e _) hN x hx,actual_classified_series]

/-- The original actual orbit FILTER defined by the source planar/stable
genus constraints is dominated by this exact classified WP kernel. No own
cardinality, classification witness, per-class MI or estimate is assumed. -/
theorem actual_classified_original_orbit_sum_le
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,wv} G) (T : MulticurveTopology.{u,v,wv,z} G H)
    (hS : S.Connected) (h d : Fin q → ℕ) (g n : ℕ)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (x : Fin r → ℝ) (hx : ∀ j, 0≤x j) :
    (∑ o∈profileOrbits T S F U h d (actualProfileAllocations S U e (g-genusDeficit r q U h)),
      (T.cut o.val).volumeProduct G x)≤
        profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x :=
  actual_profile_orbit_sum_le P G H T S hS F U h d _ (actualProfileAllocations_sum S U e _) x hx

end WP.V5.Stage1.RootedProfile
