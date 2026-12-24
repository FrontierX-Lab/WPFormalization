import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteStrips

/-! The exact local sides away from contacts of finitely many strips. -/

set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter _root_.Topology

/-- Away from the old-interface contacts, a point of the assigned frontier
sees exactly one of the old side, a filled strip, or the exterior of an
emptied strip. All these descriptions hold on a neighborhood of the point. -/
theorem assignedRelativeSide_frontier_locally_off_contacts
    {T ι : Type*} [TopologicalSpace T] {D : Set T} {V : ι → Set T} {P N : Finset ι}
    (hD : IsOpen D) (hV : ∀ k, IsOpen (V k)) (hPN : Disjoint P N)
    (hVV : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j))))
    {x : T} (hx : x ∈ frontier (assignedRelativeSide D V P N))
    (hNot : x ∉ frontier D ∩ ((⋃ k ∈ P, frontier (V k)) ∪ ⋃ k ∈ N, frontier (V k))) :
    (∀ᶠ y in 𝓝 x, y ∈ assignedRelativeSide D V P N ↔ y ∈ D) ∨
      (∃ k ∈ P, ∀ᶠ y in 𝓝 x, y ∈ assignedRelativeSide D V P N ↔ y ∈ V k) ∨
      (∃ k ∈ N, ∀ᶠ y in 𝓝 x, y ∈ assignedRelativeSide D V P N ↔ y ∉ closure (V k)) := by
  classical
  let U (S : Finset ι) := ⋃ k ∈ S, V k
  have hOther {k : ι} (hxV : x ∈ closure (V k)) {S : Finset ι} (hk : k ∉ S) :
      x ∉ closure (U S) := by
    change x ∉ closure (⋃ i ∈ S, V i)
    rw [S.closure_biUnion]
    intro h
    obtain ⟨i, hi, hxI⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (hVV (show k ≠ i from fun eq => hk (eq ▸ hi))) hxV hxI
  have hEventually {S : Set T} (hS : IsClosed S) (hx : x ∉ S) :
      ∀ᶠ y in 𝓝 x, y ∉ S := hS.isOpen_compl.mem_nhds hx
  have hSingle {S : Finset ι} {k : ι} (hk : k ∈ S)
      (hxV : x ∈ closure (V k)) :
      (∀ᶠ y in 𝓝 x, y ∈ U S ↔ y ∈ V k) ∧
      (∀ᶠ y in 𝓝 x, y ∈ closure (U S) ↔ y ∈ closure (V k)) := by
    have hOnly : U S = V k ∪ U (S.erase k) := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
        by_cases e : i = k
        · exact Or.inl (e ▸ hyi)
        · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨e, hi⟩, hyi⟩)
      · rintro (hy | hy)
        · exact mem_iUnion₂.mpr ⟨k, hk, hy⟩
        · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_of_mem_erase hi, hyi⟩
    have hAvoid := hEventually isClosed_closure (hOther hxV (Finset.notMem_erase k S))
    constructor
    · filter_upwards [hAvoid] with y hy
      rw [hOnly, mem_union, or_iff_left (fun h => hy (subset_closure h))]
    · filter_upwards [hAvoid] with y hy
      rw [hOnly, closure_union, mem_union, or_iff_left hy]
  rcases frontier_after_finite_strip_assignment_subset D V P N hD hV hPN hVV hx with
    (hOld | hFill) | hEmpty
  · have hAvoid {S : Finset ι} (hSub :
        (⋃ k ∈ S, frontier (V k)) ⊆
          (⋃ k ∈ P, frontier (V k)) ∪ ⋃ k ∈ N, frontier (V k))
        (hxS : x ∉ U S) : x ∉ closure (U S) := by
      change x ∉ closure (⋃ i ∈ S, V i)
      rw [S.closure_biUnion]
      intro h
      obtain ⟨i, hi, hxI⟩ := mem_iUnion₂.mp h
      have hxF : x ∈ frontier (V i) := by
        rw [frontier, (hV i).interior_eq]
        exact ⟨hxI, fun h => hxS (mem_iUnion₂.mpr ⟨i, hi, h⟩)⟩
      exact hNot ⟨hOld.1, hSub (mem_iUnion₂.mpr ⟨i, hi, hxF⟩)⟩
    left
    filter_upwards [hEventually isClosed_closure (hAvoid subset_union_left (hOld.2 ∘ Or.inl)),
      hEventually isClosed_closure (hAvoid subset_union_right (hOld.2 ∘ Or.inr))] with y hP hN
    change (y ∈ (D ∪ U P) \ closure (U N)) ↔ y ∈ D
    have hy : y ∉ U P := fun h => hP (subset_closure h)
    simp only [Set.mem_sdiff, mem_union, hy, hN, or_false, not_false_eq_true, and_true]
  · obtain ⟨k, hk, hFk, hxD⟩ := mem_iUnion₂.mp hFill
    have hxNot : x ∉ closure D := by
      intro hCl
      have hxF : x ∈ frontier D := ⟨hCl, hD.interior_eq.symm ▸ hxD⟩
      exact hNot ⟨hxF, Or.inl (mem_iUnion₂.mpr ⟨k, hk, hFk⟩)⟩
    have hkN : k ∉ N := fun h => Finset.disjoint_left.mp hPN hk h
    refine Or.inr (Or.inl ⟨k, hk, ?_⟩)
    filter_upwards [hEventually isClosed_closure hxNot,
      hEventually isClosed_closure (hOther hFk.1 hkN), (hSingle hk hFk.1).1] with y hy hN hP
    change (y ∈ (D ∪ U P) \ closure (U N)) ↔ y ∈ V k
    have hyD : y ∉ D := fun h => hy (subset_closure h)
    simp only [Set.mem_sdiff, mem_union, hN, not_false_eq_true, and_true, hyD, false_or, hP]
  · obtain ⟨k, hk, hFk, hxCl⟩ := mem_iUnion₂.mp hEmpty
    have hxD : x ∈ D := by
      by_contra hMissing
      have hxF : x ∈ frontier D := ⟨hxCl, hD.interior_eq.symm ▸ hMissing⟩
      exact hNot ⟨hxF, Or.inr (mem_iUnion₂.mpr ⟨k, hk, hFk⟩)⟩
    refine Or.inr (Or.inr ⟨k, hk, ?_⟩)
    filter_upwards [hD.mem_nhds hxD, (hSingle hk hFk.1).2] with y hy hN
    change ((y ∈ D ∨ y ∈ U P) ∧ y ∉ closure (U N)) ↔ y ∉ closure (V k)
    simp only [hy, true_or, true_and, hN]

/-- Near any point in an active strip closure, the assigned side is the
single fill or empty operation at that strip. This includes the actual
contacts with the old interface. -/
theorem assignedRelativeSide_locally_at_active_strip
    {T ι : Type*} [TopologicalSpace T] {D : Set T} {V : ι → Set T} {P N : Finset ι}
    (hPN : Disjoint P N)
    (hVV : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j))))
    {k : ι} {x : T} (hx : x ∈ closure (V k)) :
    ∃ W : Set T, IsOpen W ∧ x ∈ W ∧
      (k ∈ P → assignedRelativeSide D V P N ∩ W = (D ∪ V k) ∩ W) ∧
      (k ∈ N → assignedRelativeSide D V P N ∩ W = (D \ closure (V k)) ∩ W) := by
  classical
  let M := (P ∪ N).erase k
  let W := (closure (⋃ i ∈ M, V i))ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hxW : x ∈ W := by
    change x ∉ closure (⋃ i ∈ M, V i)
    rw [M.closure_biUnion]
    intro h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (hVV (Finset.ne_of_mem_erase hi)) hxi hx
  have hSingle {y : T} (hy : y ∈ W) {i : ι}
      (hi : i ∈ P ∪ N) (hyi : y ∈ closure (V i)) : i = k := by
    by_contra h
    apply hy
    rw [M.closure_biUnion]
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨h, hi⟩, hyi⟩
  have hP {y : T} (hy : y ∈ W) :
      y ∈ (⋃ i ∈ P, V i) ↔ k ∈ P ∧ y ∈ V k := by
    constructor
    · intro h
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp h
      have e := hSingle hy (Finset.mem_union.mpr (Or.inl hi)) (subset_closure hyi)
      exact ⟨e ▸ hi, e ▸ hyi⟩
    · rintro ⟨hk, hyV⟩
      exact mem_iUnion₂.mpr ⟨k, hk, hyV⟩
  have hN {y : T} (hy : y ∈ W) :
      y ∈ closure (⋃ i ∈ N, V i) ↔ k ∈ N ∧ y ∈ closure (V k) := by
    rw [N.closure_biUnion]
    constructor
    · intro h
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp h
      have e := hSingle hy (Finset.mem_union.mpr (Or.inr hi)) hyi
      exact ⟨e ▸ hi, e ▸ hyi⟩
    · rintro ⟨hk, hyV⟩
      exact mem_iUnion₂.mpr ⟨k, hk, hyV⟩
  refine ⟨W, hW, hxW, fun hk => ?_, fun hk => ?_⟩
  · have hn : k ∉ N := fun h => Finset.disjoint_left.mp hPN hk h
    ext y
    by_cases hy : y ∈ W
    · simp only [assignedRelativeSide, mem_inter_iff, hy, and_true, Set.mem_sdiff, mem_union,
        hP hy, hN hy, hk, hn, true_and, false_and, not_false_eq_true]
    · simp only [mem_inter_iff, hy, and_false]
  · have hp : k ∉ P := fun h => Finset.disjoint_left.mp hPN h hk
    ext y
    by_cases hy : y ∈ W
    · simp only [assignedRelativeSide, mem_inter_iff, hy, and_true, Set.mem_sdiff, mem_union,
        hP hy, hN hy, hk, hp, true_and, false_and, or_false]
    · simp only [mem_inter_iff, hy, and_false]

/-- Compactness and disjointness of the old traces allow the old frontier to
be read from the unique component containing a chosen contact. -/
theorem finite_compact_traces_locally_one
    {T ι : Type*} [TopologicalSpace T] [T2Space T] [Finite ι] {A : ι → Set T}
    (hA : ∀ j, IsCompact (A j)) (hDisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {j : ι} {x : T} (hx : x ∈ A j) :
    ∀ᶠ y in 𝓝 x, (y ∈ ⋃ i, A i) ↔ y ∈ A j := by
  let B := ⋃ i : {i // i ≠ j}, A i.val
  have hB : IsClosed B := (isCompact_iUnion fun i : {i // i ≠ j} => hA i.val).isClosed
  have hxB : x ∉ B := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hDisj i.property) hi hx
  have hAvoid : ∀ᶠ y in 𝓝 x, y ∉ B := hB.isOpen_compl.mem_nhds hxB
  filter_upwards [hAvoid] with y hy
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    by_cases e : i = j
    · exact e ▸ hi
    · exact False.elim (hy (mem_iUnion.mpr ⟨⟨i, e⟩, hi⟩))
  · exact fun h => mem_iUnion.mpr ⟨j, h⟩

/-- Around a point of a compact embedded trace, its whole image agrees with
the image of any prescribed parameter neighborhood. -/
theorem compact_trace_locally_parameter_neighborhood
    {A T : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace T] [T2Space T]
    {f : A → T} (hf : Continuous f) (hi : Function.Injective f) {a : A}
    {U : Set A} (hU : IsOpen U) (ha : a ∈ U) :
    ∀ᶠ y in 𝓝 (f a), y ∈ range f ↔ y ∈ f '' U := by
  have hCl : IsClosed (f '' Uᶜ) := (hU.isClosed_compl.isCompact.image hf).isClosed
  have hNot : f a ∉ f '' Uᶜ := by
    rintro ⟨b, hb, he⟩
    exact hb (hi he ▸ ha)
  have hAway : ∀ᶠ y in 𝓝 (f a), y ∉ f '' Uᶜ := hCl.isOpen_compl.mem_nhds hNot
  filter_upwards [hAway] with y hy
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, by_contra fun hb => hy ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨b, _, rfl⟩
    exact mem_range_self b

end WP.Spectral.RelativeGeodesic
