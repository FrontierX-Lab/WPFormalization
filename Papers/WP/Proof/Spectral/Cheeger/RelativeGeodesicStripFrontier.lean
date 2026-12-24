import Mathlib.MeasureTheory.Measure.Real

/-! Assigning an open collar strip entirely to either side of a relative
interface. The new frontier consists of surviving old frontier and a
subset of the inner strip edge. -/

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory

variable {X : Type*} [TopologicalSpace X]

theorem frontier_union_strip_subset (D V : Set X) (hD : IsOpen D) (hV : IsOpen V) :
    frontier (D ∪ V) ⊆ (frontier D \ V) ∪ (frontier V \ D) := by
  intro x hx
  change x ∈ closure (D ∪ V) \ interior (D ∪ V) at hx
  rw [closure_union, (hD.union hV).interior_eq] at hx
  rcases hx.1 with hd | hv
  · exact Or.inl ⟨⟨hd, fun hi => hx.2 (Or.inl (hD.interior_eq ▸ hi))⟩,
      fun hv => hx.2 (Or.inr hv)⟩
  · exact Or.inr ⟨⟨hv, fun hi => hx.2 (Or.inr (hV.interior_eq ▸ hi))⟩,
      fun hd => hx.2 (Or.inl hd)⟩

theorem frontier_diff_closed_strip_subset (D V : Set X) (hD : IsOpen D) (hV : IsOpen V) :
    frontier (D \ closure V) ⊆ (frontier D \ V) ∪ (frontier V ∩ closure D) := by
  intro x hx
  change x ∈ closure (D \ closure V) \ interior (D \ closure V) at hx
  rw [(hD.sdiff isClosed_closure).interior_eq] at hx
  have hd : x ∈ closure D := closure_mono sdiff_subset hx.1
  have hDisjoint : D \ closure V ⊆ Vᶜ := fun _ hy hv => hy.2 (subset_closure hv)
  have hv : x ∉ V := by
    have h := closure_mono hDisjoint hx.1
    rwa [closure_compl, hV.interior_eq] at h
  by_cases hxD : x ∈ D
  · have hc : x ∈ closure V := by
      by_contra hn
      exact hx.2 ⟨hxD, hn⟩
    exact Or.inr ⟨⟨hc, fun hi => hv (hV.interior_eq ▸ hi)⟩, hd⟩
  · exact Or.inl ⟨⟨hd, fun hi => hxD (hD.interior_eq ▸ hi)⟩, hv⟩

/-- Either assignment clears the prescribed boundary inside the strip. -/
theorem disjoint_frontier_after_strip_assignment (D V B : Set X)
    (hD : IsOpen D) (hV : IsOpen V) (hB : B ⊆ V) :
    Disjoint B (frontier (D ∪ V)) ∧ Disjoint B (frontier (D \ closure V)) := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro x hx hcut
  · rcases frontier_union_strip_subset D V hD hV hcut with h | h
    · exact h.2 (hB hx)
    · exact h.1.2 (hV.interior_eq.symm ▸ hB hx)
  · rcases frontier_diff_closed_strip_subset D V hD hV hcut with h | h
    · exact h.2 (hB hx)
    · exact h.1.2 (hV.interior_eq.symm ▸ hB hx)

/-- The change in side area from assigning a strip is at most the area of
the strip closure. This applies to the finite area measure of the piece. -/
theorem area_change_after_strip_assignment [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (D V : Set X) :
    |μ.real (D ∪ V) - μ.real D| ≤ μ.real (closure V) ∧
      |μ.real (D \ closure V) - μ.real D| ≤ μ.real (closure V) := by
  have hu : μ.real D ≤ μ.real (D ∪ V) := measureReal_mono subset_union_left
  have hd : μ.real (D \ closure V) ≤ μ.real D := measureReal_mono sdiff_subset
  have hV : μ.real V ≤ μ.real (closure V) := measureReal_mono subset_closure
  have hsub : D ⊆ (D \ closure V) ∪ closure V := by
    intro x hx
    by_cases hv : x ∈ closure V
    · exact Or.inr hv
    · exact Or.inl ⟨hx, hv⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonpos (sub_nonpos.mpr hd)]
  constructor
  · have hbound := measureReal_union_le (μ := μ) D V
    linarith
  · have hbound := (measureReal_mono (μ := μ) hsub).trans
      (measureReal_union_le (μ := μ) (D \ closure V) (closure V))
    linarith

end WP.Spectral.RelativeGeodesic
