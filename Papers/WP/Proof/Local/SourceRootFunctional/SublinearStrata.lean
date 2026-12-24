import Papers.WP.Proof.Spectral.V5CarrierBookkeepingStatements

/-! The stable strata of a fixed block pattern in Appendix S.
The stable subset is transported to one common block type before summing. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.RootFunctional

open Finset WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- The stable blocks of an allocation, written in the common numbering
of a fixed pattern. -/
def stableMask (D : ComplementaryAllocation) {b : ℕ} (hBlocks : D.blocks = b) :
    Finset (Fin b) :=
  D.stableVertices.map (finCongr hBlocks).toEmbedding

theorem stableMask_card (D : ComplementaryAllocation) {b : ℕ} (hBlocks : D.blocks = b) :
    (stableMask D hBlocks).card = D.stableVertices.card :=
  card_map _

theorem stableMask_nonempty (D : ComplementaryAllocation) {b : ℕ}
    (hBlocks : D.blocks = b) : (stableMask D hBlocks).Nonempty := by
  have hr : D.root ∈ D.stableVertices :=
    mem_filter.mpr ⟨mem_univ _, D.root_stable_before_cusps⟩
  exact ⟨Fin.cast hBlocks D.root, mem_map.mpr ⟨D.root, hr, rfl⟩⟩

/-- The enumeration stays in the fixed block numbering. -/
def stableMaskEnumeration {b : ℕ} (mask : Finset (Fin b)) :
    Fin mask.card ↪ Fin b :=
  (mask.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem univ_map_stableMaskEnumeration {b : ℕ} (mask : Finset (Fin b)) :
    (univ : Finset (Fin mask.card)).map (stableMaskEnumeration mask) = mask := by
  let e : Fin mask.card ≃o ↥mask := mask.orderIsoOfFin rfl
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have hmem : (e j : Fin b) ∈ mask := (e j).property
    change (e j : Fin b) = i at hj
    exact hj ▸ hmem
  · intro hi
    refine ⟨e.symm ⟨i, hi⟩, mem_univ _, ?_⟩
    change (e (e.symm ⟨i, hi⟩) : Fin b) = i
    simp

/-- Every allocation in the stratum has precisely the same enumerated
stable vertices, after transporting the common numbering back. -/
theorem univ_map_stableMaskEnumeration_castBack (D : ComplementaryAllocation)
    {b : ℕ} {mask : Finset (Fin b)} (hBlocks : D.blocks = b)
    (hMask : stableMask D hBlocks = mask) :
    (univ : Finset (Fin mask.card)).map
      ((stableMaskEnumeration mask).trans (finCongr hBlocks.symm).toEmbedding) =
        D.stableVertices := by
  rw [← map_map, univ_map_stableMaskEnumeration, ← hMask]
  subst b
  simp [stableMask]

/-- Transported unstable leaves are the nonstable degree-one blocks of
the fixed degree vector. -/
theorem oneLeaves_map_eq_mask_complement (D : ComplementaryAllocation) {b : ℕ}
    (hBlocks : D.blocks = b) (degree : Fin b → ℕ)
    (hDegree : ∀ i, D.degree (Fin.cast hBlocks.symm i) = degree i) :
    D.oneLeaves.map (finCongr hBlocks).toEmbedding =
      univ.filter fun i => i ∉ stableMask D hBlocks ∧ degree i = 1 := by
  subst b
  ext i
  have hd : D.degree i = degree i := hDegree i
  simp only [finCongr_refl, Equiv.refl_toEmbedding, map_refl, oneLeaves, stableMask,
    stableVertices, mem_filter, mem_univ, true_and] at ⊢
  rw [← hd]
  unfold topologicalIndex
  omega

/-- Transported unstable degree-two vertices are the degree-two blocks
outside the stable mask. -/
theorem twoVertices_map_eq_mask_complement (D : ComplementaryAllocation) {b : ℕ}
    (hBlocks : D.blocks = b) (degree : Fin b → ℕ)
    (hDegree : ∀ i, D.degree (Fin.cast hBlocks.symm i) = degree i) :
    D.twoVertices.map (finCongr hBlocks).toEmbedding =
      univ.filter fun i => i ∉ stableMask D hBlocks ∧ degree i = 2 := by
  subst b
  ext i
  have hd : D.degree i = degree i := hDegree i
  simp only [finCongr_refl, Equiv.refl_toEmbedding, map_refl, twoVertices, stableMask,
    stableVertices, mem_filter, mem_univ, true_and] at ⊢
  rw [← hd]
  unfold topologicalIndex
  omega

/-- Fixing the stable mask fixes the unstable counts and hence all scalar
indices of Appendix S that are constant within a stratum. -/
theorem stableMask_common_indices (D D' : ComplementaryAllocation) {b : ℕ}
    (hBlocks : D.blocks = b) (hBlocks' : D'.blocks = b)
    (degree : Fin b → ℕ)
    (hDegree : ∀ i, D.degree (Fin.cast hBlocks.symm i) = degree i)
    (hDegree' : ∀ i, D'.degree (Fin.cast hBlocks'.symm i) = degree i)
    (hMask : stableMask D hBlocks = stableMask D' hBlocks')
    (hg : D.g = D'.g) (hh : D.carrierGenus = D'.carrierGenus)
    (ha : D.carrierCusps = D'.carrierCusps) (hk : D.slots = D'.slots) :
    D.oneLeaves.card = D'.oneLeaves.card ∧
      D.twoVertices.card = D'.twoVertices.card ∧
      D.stableVertices.card = D'.stableVertices.card ∧
      D.baseCusps = D'.baseCusps ∧ D.H = D'.H ∧ D.K = D'.K ∧
      D.deltaTopology = D'.deltaTopology := by
  have hOne : D.oneLeaves.map (finCongr hBlocks).toEmbedding =
      D'.oneLeaves.map (finCongr hBlocks').toEmbedding := by
    rw [oneLeaves_map_eq_mask_complement D hBlocks degree hDegree,
      oneLeaves_map_eq_mask_complement D' hBlocks' degree hDegree', hMask]
  have hTwo : D.twoVertices.map (finCongr hBlocks).toEmbedding =
      D'.twoVertices.map (finCongr hBlocks').toEmbedding := by
    rw [twoVertices_map_eq_mask_complement D hBlocks degree hDegree,
      twoVertices_map_eq_mask_complement D' hBlocks' degree hDegree', hMask]
  have hu : D.oneLeaves.card = D'.oneLeaves.card :=
    by simpa only [card_map] using congrArg Finset.card hOne
  have hv : D.twoVertices.card = D'.twoVertices.card :=
    by simpa only [card_map] using congrArg Finset.card hTwo
  have hw : D.stableVertices.card = D'.stableVertices.card :=
    by simpa only [stableMask_card] using congrArg Finset.card hMask
  have hH : D.H = D'.H := by rw [D.deficit_split.1, D'.deficit_split.1, hg, hh, hk, hu]
  have hK : D.K = D'.K := by rw [K, K, hH, hw]
  exact ⟨hu, hv, hw, by rw [baseCusps, baseCusps, ha, hu, hv], hH, hK,
    by rw [deltaTopology, deltaTopology, hg, hK]⟩

section Fibers

variable {ι : Type*} [DecidableEq ι]

/-- Common masks for a finite family. The value off the indexing finset
plays no role in its fibers. -/
def allocationStableMask (s : Finset ι) (data : ι → ComplementaryAllocation)
    {b : ℕ} (hBlocks : ∀ i ∈ s, (data i).blocks = b) (i : ι) : Finset (Fin b) :=
  if hi : i ∈ s then stableMask (data i) (hBlocks i hi) else ∅

theorem allocationStableMask_of_mem (s : Finset ι) (data : ι → ComplementaryAllocation)
    {b : ℕ} (hBlocks : ∀ i ∈ s, (data i).blocks = b) {i : ι} (hi : i ∈ s) :
    allocationStableMask s data hBlocks i = stableMask (data i) (hBlocks i hi) := by
  simp [allocationStableMask, hi]

theorem allocationStableMask_nonempty_of_fiber_nonempty (s : Finset ι)
    (data : ι → ComplementaryAllocation) {b : ℕ}
    (hBlocks : ∀ i ∈ s, (data i).blocks = b) (mask : Finset (Fin b))
    (h : (s.filter fun i => allocationStableMask s data hBlocks i = mask).Nonempty) :
    mask.Nonempty := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨his, hm⟩ := mem_filter.mp hi
  rw [← hm, allocationStableMask_of_mem s data hBlocks his]
  exact stableMask_nonempty (data i) (hBlocks i his)

/-- The exact finite fiber decomposition by stable blocks. -/
theorem sum_stable_mask_fibers {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (data : ι → ComplementaryAllocation) {b : ℕ}
    (hBlocks : ∀ i ∈ s, (data i).blocks = b) (f : ι → M) :
    (∑ i ∈ s, f i) =
      ∑ mask ∈ (univ : Finset (Fin b)).powerset,
        ∑ i ∈ s.filter (fun i => allocationStableMask s data hBlocks i = mask), f i := by
  exact (sum_fiberwise_of_maps_to (g := allocationStableMask s data hBlocks)
    (fun i _ => mem_powerset.mpr (subset_univ (allocationStableMask s data hBlocks i))) f).symm

/-- A uniform bound on the nonempty strata gives the source factor
`2^b` for summing all of them. -/
theorem sum_stable_mask_le (s : Finset ι) (data : ι → ComplementaryAllocation)
    {b : ℕ} (hBlocks : ∀ i ∈ s, (data i).blocks = b) (f : ι → ℝ)
    (U : ℝ) (hU : 0 ≤ U)
    (hFiber : ∀ mask : Finset (Fin b),
      (s.filter (fun i => allocationStableMask s data hBlocks i = mask)).Nonempty →
      (∑ i ∈ s.filter (fun i => allocationStableMask s data hBlocks i = mask), f i) ≤ U) :
    (∑ i ∈ s, f i) ≤ (2 ^ b : ℝ) * U := by
  rw [sum_stable_mask_fibers s data hBlocks f]
  calc
    _ ≤ ∑ _mask ∈ (univ : Finset (Fin b)).powerset, U := by
      apply sum_le_sum
      intro mask _
      by_cases h : (s.filter (fun i => allocationStableMask s data hBlocks i = mask)).Nonempty
      · exact hFiber mask h
      · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
        exact hU
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powerset, card_univ, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]

end Fibers

end WP.V5.RootFunctional
