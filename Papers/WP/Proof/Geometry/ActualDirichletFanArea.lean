import Papers.WP.Proof.Geometry.KleinRadialNull

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.CenterFans

namespace WP.Geometry.HyperbolicDirichlet

theorem isClosed_dirichletCenterFanTriangle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    IsClosed (dirichletCenterFanTriangle Γ o F hD i) := by
  apply (Set.Finite.isClosed_convexHull ℝ (by simp)).preimage continuous_klein

theorem dirichletCenterFanTriangle_subset_cell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    dirichletCenterFanTriangle Γ o F hD i ⊆ dirichletCell Γ o := by
  rw [dirichletCell_eq_klein_preimage_full Γ o F hD]
  exact preimage_mono (dirichletKleinFanTriangle_subset_full Γ o F hD i)

/-- Every possible common point of two distinct actual closed triangles lies on the
finite union of genuine radial semicircles/verticals, of zero original Poincare area. -/
theorem dirichletCenterFan_pairwise_aedisjoint (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Pairwise (fun i j : Fin (dirichletVertices Γ o F).card =>
      AEDisjoint volume (dirichletCenterFanTriangle Γ o F hD i)
        (dirichletCenterFanTriangle Γ o F hD j)) := by
  intro i j hij
  change volume (_ ∩ _) = 0
  have hn : volume (⋃ k : Fin (dirichletVertices Γ o F).card,
      klein ⁻¹' radialLine (klein o) (orderedDirichletVertex Γ o F hD k)) = 0 :=
    measure_iUnion_null fun k => volume_klein_radialLine o _ (ordered_vertex_ne_center Γ o F hD k)
  apply measure_mono_null _ hn
  intro z hz
  rw [← preimage_iUnion]
  exact dirichlet_fan_inter_subset_radials Γ hf o F hD i j hij ⟨hz.1, hz.2⟩

/-- Finite additivity of the original Poincare measure for the proved actual closed fan.
The triangle volumes are original measures, not supplied area-formula fields. -/
theorem volume_dirichletCell_eq_sum_center_fan (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    volume (dirichletCell Γ o) =
      ∑ i, volume (dirichletCenterFanTriangle Γ o F hD i) := by
  rw [dirichletCell_eq_center_fan Γ hf o F hD,
    measure_iUnion₀ (dirichletCenterFan_pairwise_aedisjoint Γ hf o F hD)
      (fun i => (isClosed_dirichletCenterFanTriangle Γ o F hD i).measurableSet.nullMeasurableSet),
    tsum_fintype]

theorem area_univ_eq_sum_center_fan (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    OrbitSurface.area Γ univ = ∑ i, volume (dirichletCenterFanTriangle Γ o F hD i) := by
  rw [area_univ_eq_volume_dirichletCell Γ o]
  exact volume_dirichletCell_eq_sum_center_fan Γ hf o F hD

theorem volume_dirichletCenterFanTriangle_ne_top (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    volume (dirichletCenterFanTriangle Γ o F hD i) ≠ ⊤ := by
  have hd : volume (dirichletCell Γ o) ≠ ⊤ := by
    rw [← area_univ_eq_volume_dirichletCell Γ o]
    exact hf
  exact ne_top_of_le_ne_top hd (measure_mono (dirichletCenterFanTriangle_subset_cell Γ o F hD i))

/-- Original arbitrary discrete/free finite-area group producer, on one shared actual
core center, original finite comparison set, original cell and all finite/ideal vertices. -/
theorem exists_actual_dirichlet_center_fan_area (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        3 ≤ (dirichletVertices Γ o F).card ∧
        fullKleinPolyhedron Γ o F = ⋃ i, dirichletKleinFanTriangle Γ o F hD i ∧
        dirichletCell Γ o = ⋃ i, dirichletCenterFanTriangle Γ o F hD i ∧
        Pairwise (fun i j : Fin (dirichletVertices Γ o F).card =>
          AEDisjoint volume (dirichletCenterFanTriangle Γ o F hD i)
            (dirichletCenterFanTriangle Γ o F hD j)) ∧
        volume (dirichletCell Γ o) = ∑ i, volume (dirichletCenterFanTriangle Γ o F hD i) ∧
        OrbitSurface.area Γ univ = ∑ i, volume (dirichletCenterFanTriangle Γ o F hD i) := by
  obtain ⟨o, ho, F, hD, hn, _⟩ := exists_actual_global_klein_polygon Γ hf
  exact ⟨o, ho, F, hD, hn, fullKleinPolyhedron_eq_center_fan Γ hf o F hD,
    dirichletCell_eq_center_fan Γ hf o F hD, dirichletCenterFan_pairwise_aedisjoint Γ hf o F hD,
    volume_dirichletCell_eq_sum_center_fan Γ hf o F hD, area_univ_eq_sum_center_fan Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
