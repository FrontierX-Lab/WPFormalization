import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCollaredNeighborhood
import Mathlib.Topology.Maps.Proper.Basic

/-! Compactness transfers finite local crossing bounds for marked thin
ribbons to the whole literal frontier, using a single positive width. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.External.ShortRegularNeighborhoodGeometry WP.V5.Stage1.SupportRelativeCandidate

/-- A sufficiently thin continuous compact rail meets a closed test set
only near floor parameters already meeting that same set. -/
theorem exists_uniform_ribbon_crossing_window {Y X : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X]
    (F : C(Y × I, X)) (K : Set X) (hK : IsClosed K) (U : Set Y) (hU : IsOpen U)
    (hFloor : ∀ y, F (y, 0) ∈ K → y ∈ U) :
    ∃ ε > 0, ∀ (y : Y) (r : I), r.val < ε → F (y,r) ∈ K → y ∈ U := by
  let Bad : Set (Y × I) := (Prod.fst ⁻¹' Uᶜ) ∩ F ⁻¹' K
  have hBad : IsClosed Bad := (hU.isClosed_compl.preimage continuous_fst).inter
    (hK.preimage F.continuous)
  have hImg : IsClosed (Prod.snd '' Bad) := isClosedMap_snd_of_compactSpace _ hBad
  have hZero : (0 : I) ∈ (Prod.snd '' Bad)ᶜ := by
    rintro ⟨⟨y,r⟩,⟨hy,hFr⟩,hr⟩
    change r = 0 at hr
    subst r
    exact hy (hFloor y hFr)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hImg.isOpen_compl.mem_nhds hZero)
  refine ⟨ε,hε,?_⟩
  intro y r hr hFr
  by_contra hy
  have hR : r ∈ ball (0 : I) ε := by
    change dist r.val (0 : ℝ) < ε
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1] using hr
  exact hBall hR ⟨(y,r),⟨hy,hFr⟩,rfl⟩

/-- If each of finitely many open parameter windows has at most one
intersection, the whole sufficiently narrow rail has at most that many. -/
theorem exists_uniform_ribbon_crossing_embedding {Y X ι : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [Finite ι]
    (F : C(Y × I, X)) (K : Set X) (hK : IsClosed K) (U : ι → Set Y) (hU : ∀ i, IsOpen (U i))
    (hFloor : ∀ y, F (y, 0) ∈ K → ∃ i, y ∈ U i)
    (hLocal : ∀ i, ∃ ε > 0, ∀ r : I, 0 < r.val → r.val < ε →
      ((fun y => F (y,r)) '' U i ∩ K).Subsingleton) :
    ∃ ε > 0, ∀ r : I, 0 < r.val → r.val < ε →
      Nonempty (↥(range (fun y => F (y,r)) ∩ K) ↪ ι) := by
  classical
  obtain ⟨δ,hδ,hSmall⟩ := exists_uniform_ribbon_crossing_window F K hK
    (⋃ i, U i) (isOpen_iUnion hU) (fun y h => mem_iUnion.mpr (hFloor y h))
  choose κ hκ hOne using hLocal
  have hNear (i : ι) : ∀ᶠ r : I in 𝓝 0, r.val < κ i :=
    (continuous_subtype_val.tendsto (0 : I)).eventually (Iio_mem_nhds (hκ i))
  obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hNear)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro r hr₀ hr
  have hR : r ∈ ball (0 : I) η := by
    change dist r.val (0 : ℝ) < η
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1] using
      hr.trans_le (min_le_right δ η)
  let Z := ↥(range (fun y => F (y,r)) ∩ K)
  have hLabel (z : Z) : ∃ i, z.val ∈ (fun y => F (y,r)) '' U i ∩ K := by
    obtain ⟨y,hy⟩ := z.property.1
    change F (y,r) = z.val at hy
    have hKy : F (y,r) ∈ K := by rw [hy]; exact z.property.2
    have hY := hSmall y r (hr.trans_le (min_le_left δ η)) hKy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hY
    exact ⟨i,⟨⟨y,hi,hy⟩,z.property.2⟩⟩
  choose label hL using hLabel
  refine ⟨⟨label,?_⟩⟩
  intro a b h
  have hB : b.val ∈ (fun y => F (y,r)) '' U (label a) ∩ K := h ▸ hL b
  exact Subtype.ext (hOne (label a) r hr₀ (hBall hR (label a)) (hL a) hB)

end WP.V5.Stage1.GeodesicNeighborhood
