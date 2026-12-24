import Papers.WP.Proof.Geometry.ActualDirichletCyclicEdges

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

namespace WP.Geometry.HyperbolicDirichlet

/-- Every actual cyclic edge is the entire contact of a nonconstant original comparison
from the same F.  This constructs an original site label, rather than merely a new line. -/
theorem cyclic_edge_eq_original_contact (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    ∃ γ : F, (kleinComparisonAffine o ((γ : Γ) • o)).contLinear ≠ 0 ∧
      {z ∈ fullKleinPolyhedron Γ o F | kleinDistanceForm o ((γ : Γ) • o) z = 0} =
        segment ℝ (orderedDirichletVertex Γ o F hD i)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := by
  let a := orderedDirichletVertex Γ o F hD i
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)
  let m := midpoint ℝ a b
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hmseg : m ∈ openSegment ℝ a b := midpoint_mem_openSegment a b
  have hmfront : m ∈ frontier (fullKleinPolyhedron Γ o F) :=
    cyclic_neighbour_chord_subset_frontier Γ hf o F hD i
      (openSegment_subset_segment _ _ _ hmseg)
  obtain ⟨J, A, B, hcover, hj⟩ := exists_dirichlet_supporting_segment_cover Γ hf o F hD
  rw [hcover] at hmfront
  obtain ⟨r, hmr⟩ := mem_iUnion.mp hmfront
  obtain ⟨hnz, hcontact, hA, hB, _, _, _⟩ := hj r
  let f : F → ℂ →ᴬ[ℝ] ℝ := fun γ => kleinComparisonAffine o ((γ : Γ) • o)
  have heq : affineRegion f = fullKleinPolyhedron Γ o F := affineRegion_comparisons Γ o F
  have hface : affineContact f (r : F) =
      {z ∈ fullKleinPolyhedron Γ o F |
        kleinDistanceForm o (((r : F) : Γ) • o) z = 0} := by
    ext z
    simp only [affineContact, heq, f, kleinComparisonAffine_apply]
  have hmFace : m ∈ affineContact f (r : F) := by rw [hface, hcontact]; exact hmr
  have hae := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  have hbe := orderedDirichletVertex_mem_extremePoints Γ o F hD
    (finRotate (dirichletVertices Γ o F).card i)
  have haR : a ∈ affineRegion f := by rw [heq]; exact hae.1
  have hbR : b ∈ affineRegion f := by rw [heq]; exact hbe.1
  have haFace := (isExtreme_affineContact f (r : F)).left_mem_of_mem_openSegment
    haR hbR hmFace hmseg
  have hbFace := (isExtreme_affineContact f (r : F)).right_mem_of_mem_openSegment
    haR hbR hmFace hmseg
  have haSeg : a ∈ segment ℝ (A r) (B r) := by rw [← hcontact, ← hface]; exact haFace
  have hbSeg : b ∈ segment ℝ (A r) (B r) := by rw [← hcontact, ← hface]; exact hbFace
  have hAP : A r ∈ fullKleinPolyhedron Γ o F :=
    ((mem_dirichletVertices_iff Γ o F (A r)).mp hA).1
  have hBP : B r ∈ fullKleinPolyhedron Γ o F :=
    ((mem_dirichletVertices_iff Γ o F (B r)).mp hB).1
  have haEnd := (mem_extremePoints_iff_forall_segment.mp hae).2 (A r) hAP (B r) hBP haSeg
  have hbEnd := (mem_extremePoints_iff_forall_segment.mp hbe).2 (A r) hAP (B r) hBP hbSeg
  have hab : a ≠ b := orderedDirichletVertex_adjacent_ne Γ hf o F hD i
  refine ⟨(r : F), hnz, ?_⟩
  rw [hcontact]
  rcases haEnd with hAa | hBa
  · rcases hbEnd with hAb | hBb
    · exact (hab (hAa.symm.trans hAb)).elim
    · rw [hAa, hBb]
  · rcases hbEnd with hAb | hBb
    · rw [hBa, hAb, segment_symm]
    · exact (hab (hBa.symm.trans hBb)).elim

/-- The original actual global finite Klein polygon: complete true boundary cycle, each
edge an entire original comparison contact, original center/sites and all ideal vertices.
No side pairing, ideal area formula, finite-type or Gauss–Bonnet data are assumed. -/
theorem exists_actual_global_klein_polygon (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        3 ≤ (dirichletVertices Γ o F).card ∧
        Set.range (orderedDirichletVertex Γ o F hD) =
          (fullKleinPolyhedron Γ o F).extremePoints ℝ ∧
        convexHull ℝ (Set.range (orderedDirichletVertex Γ o F hD)) = fullKleinPolyhedron Γ o F ∧
        fullKleinPolyhedron Γ o F ⊆ closedBall (0 : ℂ) 1 ∧
        klein '' dirichletCell Γ o = ball (0 : ℂ) 1 ∩ fullKleinPolyhedron Γ o F ∧
        closure (klein '' dirichletCell Γ o) = fullKleinPolyhedron Γ o F ∧
        frontier (fullKleinPolyhedron Γ o F) =
          ⋃ i : Fin (dirichletVertices Γ o F).card,
            segment ℝ (orderedDirichletVertex Γ o F hD i)
              (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ∧
        (∀ i : Fin (dirichletVertices Γ o F).card, ∃ γ : F,
          (kleinComparisonAffine o ((γ : Γ) • o)).contLinear ≠ 0 ∧
          {z ∈ fullKleinPolyhedron Γ o F | kleinDistanceForm o ((γ : Γ) • o) z = 0} =
            segment ℝ (orderedDirichletVertex Γ o F hD i)
              (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) ∧
        (∀ i : Fin (dirichletVertices Γ o F).card,
          orderedDirichletVertex Γ o F hD i ≠
            orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ∧
        ∀ i : Fin (dirichletVertices Γ o F).card, ‖orderedDirichletVertex Γ o F hD i‖ ≤ 1 := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, three_le_dirichletVertices_card Γ hf o F hD, ?_,
    convexHull_orderedDirichletVertex_range Γ hf o F hD,
    fullKleinPolyhedron_subset_disk Γ hf o F hD, klein_image_cell_full Γ o F hD,
    closure_klein_cell_eq_full Γ hf o F hD, frontier_eq_cyclic_neighbour_chords Γ hf o F hD,
    cyclic_edge_eq_original_contact Γ hf o F hD, orderedDirichletVertex_adjacent_ne Γ hf o F hD, ?_⟩
  · rw [orderedDirichletVertex_range, coe_dirichletVertices]
  · intro i
    exact dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD i).2

end WP.Geometry.HyperbolicDirichlet
