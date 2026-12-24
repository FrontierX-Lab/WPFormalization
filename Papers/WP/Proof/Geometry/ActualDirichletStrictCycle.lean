import Papers.WP.Proof.Geometry.MappedCenterAngleSum
import Papers.WP.Proof.Geometry.ActualGlobalKleinPolygon

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.CyclicBoundary WP.Geometry.PlanarFaces WP.Geometry.FiniteHalfspaces
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicDirichlet

theorem neighbourEdgeAffine_orientation (c a b z : ℂ) (ha : a - c ≠ 0) :
    Complex.normSq (a - c) * neighbourEdgeAffine c a b z = -orient a b z := by
  have hn := (Complex.normSq_pos.mpr ha).ne'
  have hd : (a.re - c.re) ^ 2 + (a.im - c.im) ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq] using hn
  simp only [neighbourEdgeAffine_apply, normalizedEdgeValue, orient, cross,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  field_simp [hd]
  ring

/-- The original nonconstant actual neighbor supporting line is strictly negative at
any other actual extreme vertex. Three distinct collinear extremes would contradict extremeness. -/
theorem cyclic_edge_strict_on_other_vertices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i j : Fin (dirichletVertices Γ o F).card) (hji : j ≠ i)
    (hjn : j ≠ finRotate (dirichletVertices Γ o F).card i) :
    neighbourEdgeAffine (klein o) (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
        (orderedDirichletVertex Γ o F hD j) < 0 := by
  let p := orderedDirichletVertex Γ o F hD
  let n := (dirichletVertices Γ o F).card
  let f := neighbourEdgeAffine (klein o) (p i) (p (finRotate n i))
  have hnorm := ordered_vertex_ne_center Γ o F hD i
  have hgap := cyclic_neighbour_ratio_im_pos Γ hf o F hD i
  have hlin : f.contLinear ≠ 0 := neighbourEdgeAffine_linear_ne_zero _ _ _ hnorm hgap
  have hle : ∀ z ∈ fullKleinPolyhedron Γ o F, f z ≤ 0 :=
    cyclic_edge_nonpos_on_full_polyhedron Γ hf o F hD i
  have hi := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  have hn := orderedDirichletVertex_mem_extremePoints Γ o F hD (finRotate n i)
  have hj := orderedDirichletVertex_mem_extremePoints Γ o F hD j
  apply lt_of_le_of_ne (hle _ hj.1)
  intro he
  let fs : Fin 1 → ℂ →ᴬ[ℝ] ℝ := fun _ => f
  have hsub : fullKleinPolyhedron Γ o F ⊆ affineRegion fs := by
    intro z hz k
    exact hle z hz
  have hc := collinear_affineContact fs 0 hlin
  have hcol : Collinear ℝ ({p i, p (finRotate n i), p j} : Set ℂ) := hc.subset (by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hsub hi.1, neighbourEdgeAffine_left _ _ _ hnorm⟩
    · exact ⟨hsub hn.1, neighbourEdgeAffine_right _ _ _⟩
    · exact ⟨hsub hj.1, he⟩)
  have hinj := orderedDirichletVertex_injective Γ o F hD
  exact no_three_collinear_extremes _ hi hn hj
    (orderedDirichletVertex_adjacent_ne Γ hf o F hD i)
    (hinj.ne hji.symm) (hinj.ne hjn.symm) hcol

theorem actual_dirichlet_strict_convex_cycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    StrictConvexCycle (orderedDirichletVertex Γ o F hD) := by
  intro i j hji hjn
  have hn := cyclic_edge_strict_on_other_vertices Γ hf o F hD i j hji hjn
  have he := neighbourEdgeAffine_orientation (klein o)
    (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
    (orderedDirichletVertex Γ o F hD j) (ordered_vertex_ne_center Γ o F hD i)
  have hp := mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (ordered_vertex_ne_center Γ o F hD i)) hn
  linarith

theorem actual_dirichlet_center_strict_side (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    0 < orient (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) (klein o) := by
  have he := neighbourEdgeAffine_orientation (klein o)
    (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
    (klein o) (ordered_vertex_ne_center Γ o F hD i)
  rw [neighbourEdgeAffine_center] at he
  have hp := mul_pos (Complex.normSq_pos.mpr (ordered_vertex_ne_center Γ o F hD i))
    (cyclic_neighbour_ratio_im_pos Γ hf o F hD i)
  nlinarith

end WP.Geometry.HyperbolicDirichlet
