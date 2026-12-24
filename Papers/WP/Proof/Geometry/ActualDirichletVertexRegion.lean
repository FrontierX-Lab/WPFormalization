import Papers.WP.Proof.Geometry.DirichletFiniteVertices

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

theorem dirichletVertices_nonempty (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    (dirichletVertices Γ o F).Nonempty := by
  obtain ⟨v, hv⟩ := (isCompact_fullKleinPolyhedron Γ hf o F hD).extremePoints_nonempty
    ⟨klein o, interior_subset (klein_center_interior_full Γ o F hD)⟩
  exact ⟨v, (mem_dirichletVertices_iff Γ o F v).mpr hv⟩

theorem klein_center_interior_vertex_hull (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    klein o ∈ interior (convexHull ℝ (dirichletVertices Γ o F : Set ℂ)) := by
  rw [convexHull_dirichletVertices Γ hf o F hD]
  exact klein_center_interior_full Γ o F hD

/-- Finite extreme vertices of the same actual Dirichlet region at any actual eighth-core
basepoint.  No vertex order or exclusion of ideal vertices is assumed. -/
theorem exists_finite_dirichlet_vertex_region (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ F : Finset Γ, ∃ V : Finset ℂ,
      dirichletCell Γ o = finiteDirichletRegion Γ o F ∧
      (V : Set ℂ) = (fullKleinPolyhedron Γ o F).extremePoints ℝ ∧
      convexHull ℝ (V : Set ℂ) = fullKleinPolyhedron Γ o F ∧
      closure (klein '' dirichletCell Γ o) = convexHull ℝ (V : Set ℂ) ∧
      klein '' dirichletCell Γ o = ball (0 : ℂ) 1 ∩ convexHull ℝ (V : Set ℂ) ∧
      klein o ∈ interior (convexHull ℝ (V : Set ℂ)) ∧
      V.Nonempty ∧ ∀ v ∈ V, ‖v‖ ≤ 1 := by
  obtain ⟨F, hD, _⟩ := exists_compact_full_klein_region Γ hf o ho
  exact ⟨F, dirichletVertices Γ o F, hD, coe_dirichletVertices Γ o F,
    convexHull_dirichletVertices Γ hf o F hD, closure_klein_cell_eq_vertex_hull Γ hf o F hD,
    klein_cell_eq_disk_vertex_hull Γ hf o F hD, klein_center_interior_vertex_hull Γ hf o F hD,
    dirichletVertices_nonempty Γ hf o F hD, dirichletVertices_norm_le_one Γ hf o F hD⟩

/-- Actual original-group existence with only the original discrete, free, finite-area
hypotheses.  The center, comparisons, and vertices are constructed on the same objects. -/
theorem exists_actual_finite_dirichlet_vertices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ V : Finset ℂ,
        dirichletCell Γ o = finiteDirichletRegion Γ o F ∧
        (V : Set ℂ) = (fullKleinPolyhedron Γ o F).extremePoints ℝ ∧
        convexHull ℝ (V : Set ℂ) = fullKleinPolyhedron Γ o F ∧
        closure (klein '' dirichletCell Γ o) = convexHull ℝ (V : Set ℂ) ∧
        klein '' dirichletCell Γ o = ball (0 : ℂ) 1 ∩ convexHull ℝ (V : Set ℂ) ∧
        klein o ∈ interior (convexHull ℝ (V : Set ℂ)) ∧
        V.Nonempty ∧ ∀ v ∈ V, ‖v‖ ≤ 1 := by
  obtain ⟨o, ho, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, exists_finite_dirichlet_vertex_region Γ hf o ho⟩

end WP.Geometry.HyperbolicDirichlet
