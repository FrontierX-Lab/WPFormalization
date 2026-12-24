import Papers.WP.Proof.Combinatorics.ProfileAggregate.MixedEdgeCoefficient
import Papers.WP.Proof.Combinatorics.RootedNonleading.Weighted
import Papers.WP.Proof.Combinatorics.RootedBounds.Cover

/-! Sum the marked exterior-edge coefficient bound over all original
genus/cusp allocations and transport it to the actual cut orbit catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open scoped BigOperators Classical
universe u v w z

namespace WP.V5.Stage1.ProfileAggregate
open Set WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfilePower WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.RootedBounds WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading

variable {r q : ℕ}

/-- The exact leading cut test with one exterior marked waist edge.
The two independent half-sides outside the carrier change the cap count. -/
def mixedAllocationLeading (S : CutSkeleton r q) (U : Finset (Fin q))
    (h a : Fin q → ℕ) : Prop :=
  (∑ i ∈ U,h i) = 0 ∧ (twoCaps S U a).card = 0 ∧ (stableOutside S U a).card = 1 ∧
    (S.emptyCuspData.internalEdges U).card = 0 ∧ carrierSlots S.emptyCuspData U = (oneCaps S U a).card

/-- The leading mixed profile, evaluated after ordering the original
complementary vertices, expresses the same five graph conditions. -/
def MixedLeading (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ \ U).card) : Prop :=
  (∑ i ∈ U,h i) = 0 ∧ p.two = 0 ∧ p.stable = 1 ∧
    (S.emptyCuspData.internalEdges U).card = 0 ∧ carrierSlots S.emptyCuspData U = p.one

private theorem mixedLeading_iff_allocation (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ \ U).card) (hp : ProfileIndex.Valid S U p)
    (N : ℕ) (hA : outsideGenus U a ∈ actualProfileAllocations S U p.order N) :
    MixedLeading S U h p ↔ mixedAllocationLeading S U h a := by
  obtain ⟨h1,h2,hs⟩ := profile_counts_match S hS U hU a p hp N hA
  unfold MixedLeading mixedAllocationLeading
  rw [h1,h2,hs]

private abbrev mixedProfiles (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) :=
  (stableProfiles S U).filter (fun p => ¬MixedLeading S U h p)

private abbrev mixedGenusFamily (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ) :=
  (completeGenusFamily r U h g).filter (fun a => ¬mixedAllocationLeading S U h a)

private theorem mixedKernel_le_profiles {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ) (g n : ℕ)
    (hd : genusDeficit r q U h < g) (x : Fin r → ℝ) :
    (∑ a ∈ mixedGenusFamily S U h g, rootCuspKernel P G S U d a n x) ≤
      ∑ p : mixedProfiles S U h,
        profileKernel P G S U h d g n (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x := by
  have hn (a : Fin q → ℕ) : 0 ≤ rootCuspKernel P G S U d a n x := by
    apply Finset.sum_nonneg
    intro sigma _
    split_ifs
    · exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    · exact le_rfl
  calc
    _ ≤ ∑ a ∈ mixedGenusFamily S U h g, ∑ p ∈ mixedProfiles S U h,
        if a ∈ profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha,hbad⟩ := Finset.mem_filter.mp ha
      obtain ⟨p,hp,hap⟩ := complete_genus_stable_profile_cover S hS U hU h g hd a ha
      have hv : ProfileIndex.Valid S U p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hspec := (profileGenusFamily_exact S hS U h g _ (actualProfileAllocations_sum S U p.order _) a).mp hap
      have hnon : ¬MixedLeading S U h p := fun hl =>
        hbad ((mixedLeading_iff_allocation S hS U hU h a p hv _ hspec.2.2).mp hl)
      have hp' : p ∈ mixedProfiles S U h := Finset.mem_filter.mpr ⟨hp,hnon⟩
      have hb := Finset.single_le_sum (f:=fun p =>
        if a ∈ profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0)
        (fun p _ => by split_ifs; exact hn a; exact le_rfl) hp'
      simpa only [ite_eq_left hap] using hb
    _ = ∑ p ∈ mixedProfiles S U h, ∑ a ∈ mixedGenusFamily S U h g,
        if a ∈ profileFamily S U h g p then rootCuspKernel P G S U d a n x else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ mixedProfiles S U h,
        profileKernel P G S U h d g n (actualProfileAllocations S U p.order (g-genusDeficit r q U h)) x := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ ha => (Finset.mem_filter.mp ha).2) (fun a _ _ => hn a)
    _ = _ := (Finset.sum_coe_sort (mixedProfiles S U h) _).symm

/-- The original rooted orbit classes outside the marked-waist leading
cut type, with exact original incidence and cusp labels. -/
def mixedNonleadingClassSet {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (g n : ℕ) :=
  (rootedClassSet T S U h d (g:=g) (n:=n)).filter
    (fun o => ¬mixedAllocationLeading S U h (selectedGenus T S U h o))

/-- The complete original marked exterior-edge nonleading class volume
is O(g), with every compatible outside genus and actual cusp allocation
included. The cut rank and each physical edge length are unchanged. -/
theorem mixed_nonleading_class_volume_linear_bound
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hU : U.card = 1) (e : Fin r)
    (hOutside : S.edgeVertex (e,0) ∉ U ∧ S.edgeVertex (e,1) ∉ U)
    (hCover : ∀ f : Fin r, f ≠ e → S.edgeVertex (f,0) ∈ U ∨ S.edgeVertex (f,1) ∈ U)
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, Stable (h i) (S.degree i+d i))
    (L a b N : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (hb : b < xCritical) (hN : 0 < N) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∃ g0 : ℕ, ∀ g n : ℕ,
      g0 ≤ g → (∑ i ∈ U,d i) ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ) ≤ N*(g : ℝ) →
      primitiveSaddleX g n ∈ Icc a b →
      ∀ x : Fin r → ℝ, (∀ f, x f ∈ Icc (0 : ℝ) L) →
        (∑ o ∈ mixedNonleadingClassSet T S U h d g n,(T.cut o.val).volumeProduct G x) /
          cuspVolume G g n ≤ C*(g : ℝ) := by
  let I := mixedProfiles S U h
  let t (p : I) := graphGenusThreshold (∑ i ∈ U,h i) (carrierSlots S.emptyCuspData U+2)
    (S.emptyCuspData.internalEdges U).card p.val.one p.val.two p.val.stable 2
  have hU' : U.Nonempty := Finset.card_pos.mp (by omega)
  have hP (p : I) := mixed_nonleading_profile_kernel_linear_bound P G S hS U hU e hOutside hCover h d hRoot
    p.val (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).1).2
    (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
    (Finset.mem_filter.mp p.property).2 L a b N hL ha hb hN
  choose C M hC hM bound using hP
  let g0 := 2*genusDeficit r q U h+(Finset.univ \ U).card+16+∑ p : I,t p
  have hCs : 0 ≤ ∑ p : I,C p := Finset.sum_nonneg (fun p _ => (hC p).le)
  have hMs : 0 ≤ ∑ p : I,M p := Finset.sum_nonneg (fun p _ => (hM p).le)
  refine ⟨1+∑ p : I,C p,1+∑ p : I,M p,by linarith,by linarith,g0,?_⟩
  intro g n hg hn hsize hng hs x hx
  have hdg : 2*genusDeficit r q U h+(Finset.univ \ U).card+16 ≤ g := by
    dsimp only [g0] at hg
    omega
  have hdg' : genusDeficit r q U h < g := by omega
  have hW := weighted_rooted_class_sum T (g:=g) (n:=n) S hS U hU' h hdg d
    (fun a => if ¬mixedAllocationLeading S U h a then (1 : ℝ) else 0) x (fun i => (hx i).1)
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter] at hW
  rw [show (∑ o ∈ mixedNonleadingClassSet T S U h d g n,(T.cut o.val).volumeProduct G x) =
      (∑ a ∈ mixedGenusFamily S U h g, rootCuspKernel P G S U d a n x) from hW]
  calc
    _ ≤ (∑ p : I, profileKernel P G S U h d g n
          (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x) / cuspVolume G g n :=
      div_le_div_of_nonneg_right (mixedKernel_le_profiles G S hS U hU' h d g n hdg' x) ENNReal.toReal_nonneg
    _ ≤ ∑ p : I,C p*(g : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p _
      have ht : t p ≤ ∑ p : I,t p := Finset.single_le_sum (f:=t) (fun s _ => Nat.zero_le _) (Finset.mem_univ p)
      have hG : t p ≤ g := by dsimp only [g0] at hg; omega
      have hMp : M p ≤ ∑ s : I,M s :=
        Finset.single_le_sum (f:=M) (fun s _ => (hM s).le) (Finset.mem_univ p)
      exact bound p g n hG hn ((hMp.trans (by linarith)).trans hsize) hng hs x hx
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end WP.V5.Stage1.ProfileAggregate
