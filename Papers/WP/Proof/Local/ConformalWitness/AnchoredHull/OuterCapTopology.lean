import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Measure.Basic

/-! The finite separating-waist argument that selects an outer side of an
embedded finite-area core in Appendix X. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

variable {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] [MeasurableSpace X] [Fintype ι]

/-- Of the finitely many separating boundary curves of a closed finite-area
region, one has the entire region on its finite side. The local hypothesis
just says that, on the side incident to the core, arbitrarily small
neighborhoods of a boundary point have one connected half. -/
theorem exists_finite_outer_side (μ : Measure X) (hInfinite : μ univ = ⊤)
    (Y : Set X) (hYnonempty : Y.Nonempty) (hYfinite : μ Y ≠ ⊤)
    (hRegular : closure (interior Y) = Y)
    (trace inside outside : ι → Set X)
    (hTraces : frontier Y = ⋃ i, trace i)
    (hDisjoint : Pairwise fun i j => Disjoint (trace i) (trace j))
    (hInside : ∀ i, interior Y ⊆ inside i)
    (hParts : ∀ i, inside i ∪ outside i = (trace i)ᶜ)
    (hOutFront : ∀ i, frontier (outside i) = trace i)
    (hFiniteSide : ∀ i, μ (inside i) ≠ ⊤ ∨ μ (outside i) ≠ ⊤)
    (hSlice : ∀ i, ∀ y ∈ trace i, ∀ V₀ ∈ 𝓝 y,
      ∃ V ∈ 𝓝 y, V ⊆ V₀ ∧ IsPreconnected (inside i ∩ V)) :
    ∃ i, μ (inside i) ≠ ⊤ ∧ Y ⊆ closure (inside i) := by
  have hY : IsClosed Y := hRegular ▸ isClosed_closure
  have hTraceY (i : ι) : trace i ⊆ Y := by
    intro y hy
    apply hY.frontier_subset
    rw [hTraces]
    exact mem_iUnion.mpr ⟨i, hy⟩
  let Q := Y ∪ ⋃ i, closure (outside i)
  have hQClosed : IsClosed Q := hY.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hNearY (y : X) (hy : y ∈ Y) : Q ∈ 𝓝 y := by
    by_cases hyInt : y ∈ interior Y
    · exact Filter.mem_of_superset (isOpen_interior.mem_nhds hyInt)
        (interior_subset.trans subset_union_left)
    · have hyFront : y ∈ frontier Y := by
        rw [frontier, hY.closure_eq]
        exact ⟨hy, hyInt⟩
      rw [hTraces] at hyFront
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyFront
      let Other := ⋃ j : {j : ι // j ≠ i}, trace j.val
      have hOtherClosed : IsClosed Other := isClosed_iUnion_of_finite fun j =>
        hOutFront j.val ▸ isClosed_frontier
      have hyOther : y ∉ Other := by
        intro h
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact (Set.disjoint_left.mp (hDisjoint j.property)) hj hi
      obtain ⟨V, hV, hVO, hPre⟩ :=
        hSlice i y hi Otherᶜ (hOtherClosed.isOpen_compl.mem_nhds hyOther)
      have hyCl : y ∈ closure (interior Y) := hRegular.symm ▸ hy
      obtain ⟨a, haV, haY⟩ := mem_closure_iff_nhds.mp hyCl V hV
      have hMeet : ((inside i ∩ V) ∩ interior Y).Nonempty :=
        ⟨a, ⟨hInside i haY, haV⟩, haY⟩
      have hSplit : inside i ∩ V ⊆ interior Y ∪ Yᶜ := by
        rintro b ⟨hbI, hbV⟩
        by_contra hb
        have hbY : b ∈ Y := by
          by_contra h
          exact hb (Or.inr h)
        have hbNotInt : b ∉ interior Y := fun h => hb (Or.inl h)
        have hbF : b ∈ frontier Y := by
          rw [frontier, hY.closure_eq]
          exact ⟨hbY, hbNotInt⟩
        rw [hTraces] at hbF
        obtain ⟨j, hj⟩ := mem_iUnion.mp hbF
        by_cases hjI : j = i
        · subst j
          have hNo : b ∈ (trace i)ᶜ := hParts i ▸ (Or.inl hbI : b ∈ inside i ∪ outside i)
          exact hNo hj
        · exact hVO hbV (mem_iUnion.mpr ⟨⟨j, hjI⟩, hj⟩)
      have hInInt : inside i ∩ V ⊆ interior Y :=
        hPre.subset_left_of_subset_union isOpen_interior hY.isOpen_compl
          (disjoint_compl_right.mono_left interior_subset) hSplit hMeet
      apply Filter.mem_of_superset hV
      intro b hb
      by_cases hbTr : b ∈ trace i
      · exact Or.inr (mem_iUnion.mpr ⟨i, frontier_subset_closure ((hOutFront i).symm ▸ hbTr)⟩)
      · rcases (hParts i).symm ▸ (show b ∈ (trace i)ᶜ from hbTr) with hI | hO
        · exact Or.inl (interior_subset (hInInt ⟨hI, hb⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨i, subset_closure hO⟩)
  have hQOpen : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hy with hy | hy
    · exact hNearY y hy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      rw [closure_eq_self_union_frontier, hOutFront i] at hi
      rcases hi with hi | hi
      · have hOutOpen : IsOpen (outside i) := by
          rw [← interior_eq_iff_isOpen]
          apply Subset.antisymm interior_subset
          intro z hz
          by_contra h
          have hF : z ∈ frontier (outside i) := ⟨subset_closure hz, h⟩
          have hNo : z ∈ (trace i)ᶜ := hParts i ▸ (Or.inr hz : z ∈ inside i ∪ outside i)
          exact hNo (hOutFront i ▸ hF)
        exact Filter.mem_of_superset (hOutOpen.mem_nhds hi)
          (fun _ hw => Or.inr (mem_iUnion.mpr ⟨i, subset_closure hw⟩))
      · exact hNearY y (hTraceY i hi)
  have hQAll : Q = univ := (show IsClopen Q from ⟨hQClosed, hQOpen⟩).eq_univ
    (hYnonempty.mono subset_union_left)
  have hBig : ∃ i, μ (outside i) = ⊤ := by
    by_contra! hFin
    have hO (i : ι) : μ (closure (outside i)) < ⊤ := by
      rw [closure_eq_self_union_frontier, hOutFront i]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr (hFin i),
          (measure_mono (hTraceY i)).trans_lt (lt_top_iff_ne_top.mpr hYfinite)⟩)
    have hSum : μ (⋃ i, closure (outside i)) < ⊤ :=
      (measure_iUnion_fintype_le μ _).trans_lt
        (ENNReal.sum_lt_top.mpr fun i _ => hO i)
    have hTop : μ Q < ⊤ := (measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hYfinite, hSum⟩)
    rw [hQAll, hInfinite] at hTop
    exact (lt_irrefl _) hTop
  obtain ⟨i, hi⟩ := hBig
  refine ⟨i, (hFiniteSide i).resolve_right (not_not.mpr hi), ?_⟩
  rw [← hRegular]
  exact closure_mono (hInside i)

end WP.V5.Local.ConformalWitness.AnchoredHull
