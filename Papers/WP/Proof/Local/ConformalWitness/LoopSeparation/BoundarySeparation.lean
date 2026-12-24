import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.ActualNonseparation
import Papers.WP.Proof.External.ShortComplementaryRegionGeometry
import Mathlib.Topology.Connected.Clopen

/-! Actual disk/end boundary data imply separation. This is not an existence
or essentiality input and makes no finite-area or finite-generation assumption. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.LoopSeparation

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

/-- The true endpoint quotient supplies EXACTLY the original interval trace. -/
theorem circleMap_range_eq_trace {X : Type*} [TopologicalSpace X] (f : ClosedLoop X) :
    range f.circleMap = f.trace := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    induction t using Quot.ind with
    | _ s => exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨Quot.mk loopCircleEndpoint s, rfl⟩

/-- A real nonempty frontier forces a real exterior of the closed region. -/
theorem exterior_nonempty_of_frontier {X : Type*} [TopologicalSpace X]
    (K : Set X) (hF : (frontier K).Nonempty) : Kᶜ.Nonempty := by
  by_contra hn
  have hk : K = univ := by
    ext x
    simp only [mem_univ, iff_true]
    by_contra hx
    exact hn ⟨x, hx⟩
  rw [hk, frontier_univ] at hF
  exact not_nonempty_empty hF

/-- Separation follows from the ACTUAL region, not a genus/rank label. -/
theorem frontier_separates {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsClosed K) (hi : (interior K).Nonempty)
    (ho : Kᶜ.Nonempty) : ¬IsPreconnected (frontier K)ᶜ := by
  intro hc
  have hd : Disjoint (interior K) Kᶜ := disjoint_compl_right.mono_left interior_subset
  have hCover : (frontier K)ᶜ ⊆ interior K ∪ Kᶜ := by
    rw [compl_frontier_eq_union_interior, hK.isOpen_compl.interior_eq]
  obtain ⟨x, hx⟩ := hi
  have hxF : x ∈ (frontier K)ᶜ := fun h => h.2 hx
  have hsub := hc.subset_left_of_subset_union isOpen_interior hK.isOpen_compl hd hCover
    ⟨x, hxF, hx⟩
  obtain ⟨y, hy⟩ := ho
  have hyF : y ∈ (frontier K)ᶜ := fun h => hy (hK.closure_eq ▸ h.1)
  exact hy (interior_subset (hsub hyF))

/-- Every literal embedded disk has a boundary with disconnected complement. -/
theorem disk_boundary_separates {X : Type*} [MetricSpace X]
    (f : ClosedLoop X) (D : DiskBoundedBy f) : ¬IsPreconnected f.traceᶜ := by
  let : CompactSpace ClosedDisk := by unfold ClosedDisk; infer_instance
  let K := range D.map
  have hK : IsCompact K := isCompact_range D.map.continuous
  have hi : (interior K).Nonempty := by
    let z : ClosedDisk := ⟨0, by change dist (0 : ℂ) 0 ≤ 1; simp⟩
    have hz : z ∈ {z : ClosedDisk | dist z.val 0 < 1} := by change dist (0 : ℂ) 0 < 1; simp
    have hSub : D.map '' {z : ClosedDisk | dist z.val 0 < 1} ⊆ K :=
      image_subset_range _ _
    exact ⟨D.map z, (D.inner_open.subset_interior_iff.mpr hSub) ⟨z, hz, rfl⟩⟩
  have hF : (frontier K).Nonempty := by
    rw [D.frontier_eq]
    exact ⟨f.map 0, 0, rfl⟩
  have he : frontier K = f.trace := D.frontier_eq
  rw [← he]
  exact frontier_separates K hK.isClosed hi (exterior_nonempty_of_frontier K hF)

/-- Properness/closedness of the ORIGINAL cusp-end map is essential here.
No compactness of the end or ambient surface is asserted. -/
theorem cusp_boundary_separates {X : Type*} [MetricSpace X]
    (f : ClosedLoop X) (D : CuspEndBoundedBy f) : ¬IsPreconnected f.traceᶜ := by
  let K := range D.map
  have hK : IsClosed K := D.closedEmbedding.isClosed_range
  have hi : (interior K).Nonempty := by
    let z : LoopCircle × Ici (0 : ℝ) := ⟨Quot.mk loopCircleEndpoint 0, ⟨1, by simp⟩⟩
    have hz : z ∈ {p : LoopCircle × Ici (0 : ℝ) | 0 < p.2.val} := by
      change (0 : ℝ) < 1
      exact zero_lt_one
    have hSub : D.map '' {p : LoopCircle × Ici (0 : ℝ) | 0 < p.2.val} ⊆ K :=
      image_subset_range _ _
    exact ⟨D.map z, (D.inner_open.subset_interior_iff.mpr hSub) ⟨z, hz, rfl⟩⟩
  have hF : (frontier K).Nonempty := by
    rw [D.frontier_eq]
    exact ⟨f.map 0, 0, rfl⟩
  have he : frontier K = f.trace := D.frontier_eq
  rw [← he]
  exact frontier_separates K hK hi (exterior_nonempty_of_frontier K hF)

theorem no_disk_or_cusp_of_nonseparating {X : Type*} [MetricSpace X]
    (f : ClosedLoop X) (hc : IsPathConnected f.traceᶜ) :
    IsEmpty (DiskBoundedBy f) ∧ IsEmpty (CuspEndBoundedBy f) :=
  ⟨⟨fun D => disk_boundary_separates f D hc.isConnected.isPreconnected⟩,
    ⟨fun D => cusp_boundary_separates f D hc.isConnected.isPreconnected⟩⟩

end WP.V5.Local.ConformalWitness.LoopSeparation
