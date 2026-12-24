import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms

noncomputable section
open Set

namespace WP.Geometry.PlanarFaces

/-- Three distinct collinear points cannot all be extreme points of the same set. -/
theorem no_three_collinear_extremes (S : Set ℂ) {a b c : ℂ}
    (ha : a ∈ S.extremePoints ℝ) (hb : b ∈ S.extremePoints ℝ)
    (hc : c ∈ S.extremePoints ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol : Collinear ℝ ({a, b, c} : Set ℂ)) : False := by
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hs : b ∈ openSegment ℝ a c :=
      mem_openSegment_of_ne_left_right hab hbc.symm h.mem_segment
    exact hab (hb.2 ha.1 hc.1 hs)
  · have hs : c ∈ openSegment ℝ b a :=
      mem_openSegment_of_ne_left_right hbc hac h.mem_segment
    exact hbc (hc.2 hb.1 ha.1 hs)
  · have hs : a ∈ openSegment ℝ c b :=
      mem_openSegment_of_ne_left_right hac.symm hab.symm h.mem_segment
    exact hac (ha.2 hc.1 hb.1 hs).symm

/-- Actual extreme points of a nonempty compact collinear set are precisely one or two
points.  No finite extreme-point list is supplied. -/
theorem compact_collinear_extremes_pair (K : Set ℂ) (hK : IsCompact K) (hn : K.Nonempty)
    (hcol : Collinear ℝ K) :
    ∃ a b : ℂ, a ∈ K.extremePoints ℝ ∧ b ∈ K.extremePoints ℝ ∧
      K.extremePoints ℝ = {a, b} := by
  obtain ⟨a, ha⟩ := hK.extremePoints_nonempty hn
  by_cases hs : K.extremePoints ℝ ⊆ {a}
  · refine ⟨a, a, ha, ha, ?_⟩
    simpa only [Set.pair_eq_singleton] using hs.antisymm (singleton_subset_iff.mpr ha)
  · obtain ⟨b, hb, hba⟩ := Set.not_subset.mp hs
    have hab : a ≠ b := by simpa only [mem_singleton_iff, ne_eq, eq_comm] using hba
    refine ⟨a, b, ha, hb, Set.Subset.antisymm ?_ ?_⟩
    · intro c hc
      by_cases hca : c = a
      · simp [hca]
      by_cases hcb : c = b
      · simp [hcb]
      have ht : ({a, b, c} : Set ℂ) ⊆ K := by
        intro x hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        exacts [ha.1, hb.1, hc.1]
      exact (no_three_collinear_extremes K ha hb hc hab (Ne.symm hca) (Ne.symm hcb)
        (hcol.subset ht)).elim
    · intro x hx
      rcases hx with rfl | rfl
      exacts [ha, hb]

/-- A nonempty actual compact convex collinear set is exactly the segment between its
actual extreme endpoints.  Singleton contacts are retained as degenerate segments. -/
theorem compact_convex_collinear_eq_segment (K : Set ℂ) (hK : IsCompact K)
    (hn : K.Nonempty) (hconv : Convex ℝ K) (hcol : Collinear ℝ K) :
    ∃ a b : ℂ, a ∈ K.extremePoints ℝ ∧ b ∈ K.extremePoints ℝ ∧
      K = segment ℝ a b := by
  obtain ⟨a, b, ha, hb, he⟩ := compact_collinear_extremes_pair K hK hn hcol
  have hf : (K.extremePoints ℝ).Finite := he ▸ (Set.toFinite ({a, b} : Set ℂ))
  have hh : convexHull ℝ (K.extremePoints ℝ) = K := by
    rw [← (hf.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints hK hconv
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← hh, he, convexHull_pair]

/-- The open part of a nondegenerate segment between points of S contains no extreme
point of S.  This is used only for genuinely distinct endpoints. -/
theorem openSegment_disjoint_extremes (S : Set ℂ) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    Disjoint (openSegment ℝ a b) (S.extremePoints ℝ) := by
  apply Set.disjoint_left.mpr
  intro z hz hze
  obtain ⟨haz, hbz⟩ := (mem_extremePoints.mp hze).2 a ha b hb hz
  exact hab (haz.trans hbz.symm)

end WP.Geometry.PlanarFaces
