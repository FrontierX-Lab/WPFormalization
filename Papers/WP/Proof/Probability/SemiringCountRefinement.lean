import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Data.Set.MemPartition

noncomputable section

namespace WP.Probability.CountRefinement

open Set MeasureTheory Order
attribute [local instance] Classical.propDecidable

variable {α : Type*}

theorem memPartition_decides (f : ℕ → Set α) {n : ℕ} {s : Set α}
    (hs : s ∈ memPartition f n) {i : ℕ} (hi : i < n) :
    s ⊆ f i ∨ Disjoint s (f i) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u, hu, rfl | rfl⟩ := hs
    · by_cases hin : i = n
      · subst i
        exact Or.inl inter_subset_right
      · rcases ih hu (by omega) with h | h
        · exact Or.inl (inter_subset_left.trans h)
        · exact Or.inr (h.mono_left inter_subset_left)
    · by_cases hin : i = n
      · subst i
        exact Or.inr disjoint_sdiff_left
      · rcases ih hu (by omega) with h | h
        · exact Or.inl (sdiff_subset.trans h)
        · exact Or.inr (h.mono_left sdiff_subset)

theorem inter_memPartition_mem_ring {C : Set (Set α)} (hC : IsSetRing C)
    (f : ℕ → Set α) {n : ℕ} (hf : ∀ i < n, f i ∈ C)
    {U : Set α} (hU : U ∈ C) {s : Set α} (hs : s ∈ memPartition f n) :
    U ∩ s ∈ C := by
  induction n generalizing s with
  | zero =>
    have : s = univ := hs
    simpa [this] using hU
  | succ n ih =>
    obtain ⟨u, hu, rfl | rfl⟩ := hs
    · simpa only [inter_assoc] using
        hC.inter_mem (ih (fun i hi => hf i (by omega)) hu) (hf n (by omega))
    · simpa only [inter_sdiff_assoc] using
        hC.sdiff_mem (ih (fun i hi => hf i (by omega)) hu) (hf n (by omega))

/-- A finite family in a semiring admits one common disjoint refinement in that
semiring. Each refined part lies entirely inside or entirely outside every
original member. -/
theorem exists_common_finpartition {C : Set (Set α)} (hC : IsSetSemiring C)
    {d : ℕ} (B : Fin d → Set α) (hB : ∀ i, B i ∈ C) :
    ∃ P : Finpartition (⋃ i, B i),
      (∀ s ∈ P.parts, s ∈ C) ∧
      ∀ s ∈ P.parts, ∀ i, s ⊆ B i ∨ Disjoint s (B i) := by
  classical
  let U : Set α := ⋃ i, B i
  let f : ℕ → Set α := fun i => if hi : i < d then B ⟨i, hi⟩ else ∅
  have hf (i : ℕ) (hi : i < d) : f i ∈ C := by simpa [f, hi] using hB ⟨i, hi⟩
  have hU : U ∈ supClosure C := by
    have h := hC.isSetRing_supClosure.biUnion_mem (Finset.univ : Finset (Fin d))
      (fun i _ => subset_supClosure (hB i))
    simpa [U] using h
  let S : Finset (Set α) := (finite_memPartition f d).toFinset.image (fun s => U ∩ s)
  have hSdisj : (S : Set (Set α)).PairwiseDisjoint id := by
    intro s hs t ht hst
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    exact (disjoint_memPartition f d (by simpa using hs') (by simpa using ht')
      (fun h => hst (congrArg (fun u => U ∩ u) h))).mono inter_subset_right inter_subset_right
  have hSunion : S.sup id = U := by
    rw [Finset.sup_id_set_eq_sUnion]
    ext x
    simp only [S, Finset.coe_image, sUnion_image, mem_iUnion, Finset.mem_coe,
      Set.Finite.mem_toFinset, mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨s, _, hx, _⟩
      exact hx
    · intro hx
      exact ⟨memPartitionSet f d x, memPartitionSet_mem f d x, hx,
        mem_memPartitionSet f d x⟩
  let P : Finpartition U := Finpartition.ofErase S hSdisj.supIndep hSunion
  have hP (s : Set α) (hs : s ∈ P.parts) : s ∈ supClosure C := by
    have hsS : s ∈ S := Finset.mem_of_mem_erase hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsS
    exact inter_memPartition_mem_ring hC.isSetRing_supClosure f
      (fun i hi => subset_supClosure (hf i hi)) hU (by simpa using hu)
  have hPdec (s : Set α) (hs : s ∈ P.parts) (i : Fin d) :
      s ⊆ B i ∨ Disjoint s (B i) := by
    have hsS : s ∈ S := Finset.mem_of_mem_erase hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsS
    have h := memPartition_decides f (by simpa using hu) i.isLt
    simp only [f, dite_eq_left i.isLt] at h
    exact h.imp (fun h => inter_subset_right.trans h)
      (fun h => h.mono_left inter_subset_right)
  choose Q hQ using fun s hs => hC.mem_supClosure_iff.mp (hP s hs)
  refine ⟨P.bind Q, ?_, ?_⟩
  · intro s hs
    obtain ⟨u, hu, hs⟩ := Finpartition.mem_bind.mp hs
    exact hQ u hu hs
  · intro s hs i
    obtain ⟨u, hu, hs⟩ := Finpartition.mem_bind.mp hs
    exact (hPdec u hu i).imp (fun h => (Q u hu).le hs |>.trans h)
      (fun h => h.mono_left ((Q u hu).le hs))

theorem carrier_semiring {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) :
    IsSetSemiring (RelCompactBorelWindow.carrier '' R) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB, hBe⟩ := hR.empty_mem
    exact ⟨B, hB, hBe⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    obtain ⟨C, hC, hCe⟩ := hR.intersection A hA B hB
    exact ⟨C, hC, hCe⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    obtain ⟨F, hF, hd, hFe⟩ := hR.difference A hA B hB
    refine ⟨F.image RelCompactBorelWindow.carrier, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨C, hF C hC, rfl⟩
    · intro s hs t ht hst
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp ht
      exact hd C hC D hD (fun h => hst (congrArg RelCompactBorelWindow.carrier h))
    · simpa only [Finset.coe_image, sUnion_image, Finset.mem_coe] using hFe.symm

theorem finpartition_union_filter {U B : Set α} (P : Finpartition U) (hB : B ⊆ U)
    (hdec : ∀ s ∈ P.parts, s ⊆ B ∨ Disjoint s B) :
    (⋃ s ∈ P.parts.filter (fun s => s ⊆ B), s) = B := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hs).2 hx
  · intro hx
    have hxU : x ∈ P.parts.sup id := by simpa only [P.sup_parts] using hB hx
    rw [Finset.sup_id_set_eq_sUnion] at hxU
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hxU
    have hsB : s ⊆ B := (hdec s hs).resolve_right (fun h => Set.disjoint_left.mp h hxs hx)
    exact mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hsB⟩, hxs⟩

/-- Every finite family of basis windows has a single disjoint refinement by
basis windows, with an exact finite-union representation for every input. -/
theorem exists_disjoint_window_refinement {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) {d : ℕ}
    (B : Fin d → RelCompactBorelWindow E) (hB : ∀ i, B i ∈ R) :
    ∃ (m : ℕ) (C : Fin m → RelCompactBorelWindow E) (A : Fin d → Finset (Fin m)),
      (∀ j, C j ∈ R) ∧ DisjointWindows E C ∧
      ∀ i, (B i).carrier = ⋃ j ∈ A i, (C j).carrier := by
  classical
  obtain ⟨P, hP, hdec⟩ := exists_common_finpartition (carrier_semiring hR)
    (fun i => (B i).carrier) (fun i => ⟨B i, hB i, rfl⟩)
  choose C hCR hCe using fun s : P.parts => hP s s.property
  let e : Fin P.parts.card ≃ P.parts := (Finset.equivFin P.parts).symm
  refine ⟨P.parts.card, C ∘ e, fun i => Finset.univ.filter
    (fun j => (e j : Set E) ⊆ (B i).carrier), ?_, ?_, ?_⟩
  · intro j
    exact hCR (e j)
  · intro j k hjk
    simp only [Function.comp_apply]
    rw [hCe, hCe]
    exact P.disjoint (e j).property (e k).property
      (fun h => hjk (e.injective (Subtype.ext h)))
  · intro i
    ext x
    constructor
    · intro hx
      have hxU : x ∈ P.parts.sup id := by
        rw [P.sup_parts]
        exact mem_iUnion.mpr ⟨i, hx⟩
      rw [Finset.sup_id_set_eq_sUnion] at hxU
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hxU
      have hsB : s ⊆ (B i).carrier :=
        (hdec s hs i).resolve_right (fun h => Set.disjoint_left.mp h hxs hx)
      refine mem_iUnion₂.mpr ⟨e.symm ⟨s, hs⟩, ?_, ?_⟩
      · simpa using hsB
      · simpa only [Function.comp_apply, Equiv.apply_symm_apply, hCe] using hxs
    · intro hx
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
      have hjB := (Finset.mem_filter.mp hj).2
      apply hjB
      simpa only [Function.comp_apply, hCe] using hx

theorem count_eq_sum_of_disjoint_union {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {m : ℕ}
    (B : RelCompactBorelWindow E) (C : Fin m → RelCompactBorelWindow E)
    (A : Finset (Fin m)) (hd : DisjointWindows E C)
    (hB : B.carrier = ⋃ j ∈ A, (C j).carrier) (ξ : PointMeasure E) :
    ξ.count E B = ∑ j ∈ A, ξ.count E (C j) := by
  have h := measure_biUnion_finset (μ := ξ.toMeasure) (s := A)
    (fun j _ k _ hjk => hd hjk) (fun j _ => (C j).measurableSet)
  rw [← hB, PointMeasure.count_spec] at h
  simp only [PointMeasure.count_spec] at h
  exact_mod_cast h

/-- The refinement also gives exact count-vector reconstruction, uniformly in
the point measure. -/
theorem exists_disjoint_count_refinement {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) {d : ℕ}
    (B : Fin d → RelCompactBorelWindow E) (hB : ∀ i, B i ∈ R) :
    ∃ (m : ℕ) (C : Fin m → RelCompactBorelWindow E) (A : Fin d → Finset (Fin m)),
      (∀ j, C j ∈ R) ∧ DisjointWindows E C ∧
      ∀ (ξ : PointMeasure E) i, ξ.count E (B i) = ∑ j ∈ A i, ξ.count E (C j) := by
  obtain ⟨m, C, A, hC, hd, hB⟩ := exists_disjoint_window_refinement hR B hB
  exact ⟨m, C, A, hC, hd,
    fun ξ i => count_eq_sum_of_disjoint_union (B i) C (A i) hd (hB i) ξ⟩

end WP.Probability.CountRefinement
