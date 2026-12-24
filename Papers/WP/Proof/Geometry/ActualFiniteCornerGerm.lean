import Papers.WP.Proof.Geometry.ActualDirichletCornerCone

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors WP.Geometry.CenterFans
open WP.Geometry.CornerCones

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual full PF has precisely the actual two-neighbor Euclidean cone germ.
This statement allows ideal vertices; its proof constructs the positive radius. -/
theorem exists_full_polyhedron_corner_radius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    ∃ r : ℝ, 0 < r ∧ fullKleinPolyhedron Γ o F ∩
      ball (orderedDirichletVertex Γ o F hD i) r =
        dirichletVertexCone Γ o F hD i ∩ ball (orderedDirichletVertex Γ o F hD i) r := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let prev := next.symm i
  have hcross : cross (p prev - p i) (p (next i) - p i) ≠ 0 := by
    rw [EuclideanConvexFan.cross_swap]
    exact neg_ne_zero.mpr (actual_corner_cross_pos Γ hf o F hD i).ne'
  obtain ⟨r, hr, hlocal⟩ := exists_triangle_cone_radius (p i) (p prev) (p (next i)) hcross
  refine ⟨r, hr, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hball⟩
    exact ⟨full_polyhedron_subset_vertex_cone Γ hf o F hD i hx, hball⟩
  · rintro ⟨hx, hball⟩
    exact ⟨neighbor_triangle_subset_full_polyhedron Γ o F hD i ((hlocal x hball).mp hx), hball⟩

/-- At a finite original vertex, the actual Klein image of D has the same Euclidean cone
germ. A genuine open-disk neighborhood is constructed; no ideal endpoint is removed. -/
theorem exists_klein_cell_corner_radius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card)
    (hi : ‖orderedDirichletVertex Γ o F hD i‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ball (orderedDirichletVertex Γ o F hD i) r ⊆ ball (0 : ℂ) 1 ∧
      (klein '' dirichletCell Γ o) ∩ ball (orderedDirichletVertex Γ o F hD i) r =
        dirichletVertexCone Γ o F hD i ∩ ball (orderedDirichletVertex Γ o F hD i) r := by
  let v := orderedDirichletVertex Γ o F hD i
  obtain ⟨r, hr, hlocal⟩ := exists_full_polyhedron_corner_radius Γ hf o F hD i
  have hv : v ∈ ball (0 : ℂ) 1 := by simpa using hi
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hv)
  have hsub : ball v (min r δ) ⊆ ball (0 : ℂ) 1 :=
    (ball_subset_ball (min_le_right r δ)).trans hball
  refine ⟨min r δ, lt_min hr hδ, hsub, ?_⟩
  rw [klein_image_cell_full Γ o F hD]
  ext x
  have hb (hx : x ∈ ball v (min r δ)) : x ∈ ball v r :=
    ball_subset_ball (min_le_left r δ) hx
  constructor
  · rintro ⟨⟨_, hx⟩, hε⟩
    have hm : x ∈ fullKleinPolyhedron Γ o F ∩ ball v r := ⟨hx, hb hε⟩
    rw [hlocal] at hm
    exact ⟨hm.1, hε⟩
  · rintro ⟨hx, hε⟩
    have hm : x ∈ dirichletVertexCone Γ o F hD i ∩ ball v r := ⟨hx, hb hε⟩
    rw [← hlocal] at hm
    exact ⟨⟨hsub hε, hm.1⟩, hε⟩

/-- The fixed-list finite-corner result is available on the same actually constructed
original eighth-core center and global finite polygon. -/
theorem exists_actual_finite_klein_corner_germs (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈
        WP.Geometry.HyperbolicCusps.deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ i : Fin (dirichletVertices Γ o F).card,
          ‖orderedDirichletVertex Γ o F hD i‖ < 1 →
          ∃ r : ℝ, 0 < r ∧ ball (orderedDirichletVertex Γ o F hD i) r ⊆ ball (0 : ℂ) 1 ∧
            (klein '' dirichletCell Γ o) ∩ ball (orderedDirichletVertex Γ o F hD i) r =
              dirichletVertexCone Γ o F hD i ∩ ball (orderedDirichletVertex Γ o F hD i) r := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, exists_klein_cell_corner_radius Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
