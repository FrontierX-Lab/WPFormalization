import Papers.WP.Proof.Geometry.ActualEvenCanonicalArea

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B" => boundary Γ C

/-- Normal original finite-cut data prove canonical E finite area and both exact area branches. -/
theorem exists_actual_finiteCut_even_area :
    ∃ ho : z ∈ interior C,
      let E := wallEvenSL Γ C z ho
      letI := wallEvenSL_discrete Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
        z ho
      letI := wallEvenSL_free Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
        z ho
      OrbitSurface.area E univ ≤ 2 * (Q).area univ ∧
      OrbitSurface.area E univ ≠ ⊤ ∧
      ((B).Nonempty → OrbitSurface.area E univ = 2 * (Q).area univ) ∧
      (B = ∅ → ((Q).area).map (wallLeftMap Γ C z ho) = OrbitSurface.area E ∧
        OrbitSurface.area E univ = (Q).area univ) := by
  have ho : z ∈ interior C := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  have hi := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  refine ⟨ho, ?_⟩
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  have hfinite : canonicalArea Γ C univ ≠ ⊤ := by
    rw [← finiteCutQuotientSurface_area Δ hf F hs hd z hz]
    exact (Q).finite_area
  have htwo : 2 * canonicalArea Γ C univ ≠ ⊤ := by
    rw [two_mul]
    exact ENNReal.add_ne_top.mpr ⟨hfinite, hfinite⟩
  have hnonempty : (B).Nonempty →
      OrbitSurface.area (wallEvenSL Γ C z ho) univ = 2 * canonicalArea Γ C univ := by
    intro hB
    let : Nonempty B := hB.to_subtype
    obtain ⟨i⟩ := exists_wall_of_boundary_nonempty Γ C hi hgeo hB
    exact wallMaps_area_univ Γ C z ho hi hc hconv hgeo i
  have hempty : B = ∅ →
      (canonicalArea Γ C).map (wallLeftMap Γ C z ho) =
          OrbitSurface.area (wallEvenSL Γ C z ho) ∧
        OrbitSurface.area (wallEvenSL Γ C z ho) univ = canonicalArea Γ C univ := by
    intro hB
    exact ⟨wallEmpty_area_map Γ C z ho hi hc hconv hgeo hB,
      wallEmpty_area_univ Γ C z ho hi hc hconv hgeo hB⟩
  have hbound : OrbitSurface.area (wallEvenSL Γ C z ho) univ ≤
      2 * canonicalArea Γ C univ := by
    by_cases hB : (B).Nonempty
    · exact (hnonempty hB).le
    · have hB0 : B = ∅ := not_nonempty_iff_eq_empty.mp hB
      rw [(hempty hB0).2, two_mul]
      exact le_add_of_nonneg_right (by positivity)
  rw [finiteCutQuotientSurface_area Δ hf F hs hd z hz]
  exact ⟨hbound, ne_top_of_le_ne_top htwo hbound, hnonempty, hempty⟩

/-- The SAME finite-cut metric double has the sum of original Q areas and canonical E measure. -/
theorem exists_actual_finiteCut_even_double_area (hB : (B).Nonempty) :
    ∃ ho : z ∈ interior C, ∃ i : BoundaryWall C,
      let E := wallEvenSL Γ C z ho
      letI := wallEvenSL_discrete Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
        z ho
      letI := wallEvenSL_free Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
        z ho
      letI : Nonempty B := hB.to_subtype
      letI : MeasurableSpace (finiteCutMetricDouble Δ F z hB) :=
        borel (finiteCutMetricDouble Δ F z hB)
      letI : BorelSpace (finiteCutMetricDouble Δ F z hB) := ⟨rfl⟩
      ∃ e : finiteCutMetricDouble Δ F z hB ≃ᵢ OrbitSurface E,
        wallDoubleArea Γ C = ((Q).area).map (finiteCutDoubleLeft Δ F z hB) +
          ((Q).area).map (finiteCutDoubleRight Δ F z hB) ∧
        ((Q).area).map (wallLeftMap Γ C z ho) + ((Q).area).map (wallRightMap Γ C z ho i) =
          OrbitSurface.area E ∧
        MeasurePreserving e (wallDoubleArea Γ C) (OrbitSurface.area E) ∧
        (∀ p : (Q).Point, e (finiteCutDoubleLeft Δ F z hB p) = wallLeftMap Γ C z ho p ∧
          e (finiteCutDoubleRight Δ F z hB p) = wallRightMap Γ C z ho i p) ∧
        OrbitSurface.area E univ = 2 * (Q).area univ ∧ OrbitSurface.area E univ ≠ ⊤ := by
  have ho : z ∈ interior C := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  have hi := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  obtain ⟨i⟩ := exists_wall_of_boundary_nonempty Γ C hi hgeo hB
  refine ⟨ho, i, ?_⟩
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  let : Nonempty B := hB.to_subtype
  let : MeasurableSpace (finiteCutMetricDouble Δ F z hB) :=
    borel (finiteCutMetricDouble Δ F z hB)
  let : BorelSpace (finiteCutMetricDouble Δ F z hB) := ⟨rfl⟩
  let e := wallDoubleEquiv Γ C z ho hi hc hconv hgeo i
  have heq := wallMaps_area_univ Γ C z ho hi hc hconv hgeo i
  have hfinite : canonicalArea Γ C univ ≠ ⊤ := by
    rw [← finiteCutQuotientSurface_area Δ hf F hs hd z hz]
    exact (Q).finite_area
  have hfiniteE : OrbitSurface.area (wallEvenSL Γ C z ho) univ ≠ ⊤ := by
    rw [heq, two_mul]
    exact ENNReal.add_ne_top.mpr ⟨hfinite, hfinite⟩
  refine ⟨e, ?_, ?_, wallDoubleEquiv_measurePreserving Γ C z ho hi hc hconv hgeo i,
    ?_, ?_, hfiniteE⟩
  · rfl
  · rw [finiteCutQuotientSurface_area Δ hf F hs hd z hz]
    exact wallMaps_area_sum Γ C z ho hi hc hconv hgeo i
  · intro p
    exact ⟨(wallDoubleMap_sides Γ C z ho hi hc hconv hgeo i).1 p,
      (wallDoubleMap_sides Γ C z ho hi hc hconv hgeo i).2 p⟩
  · rwa [finiteCutQuotientSurface_area Δ hf F hs hd z hz]

end WP.Geometry.HyperbolicModel.FiniteCut
