import Papers.WP.Proof.Geometry.FiniteAffineHull
import Mathlib.Analysis.Convex.Strict.Extreme
import Papers.WP.Proof.Geometry.CompactKleinDirichlet

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.FiniteHalfspaces

namespace WP.Geometry.HyperbolicDirichlet

/-- The same original Klein distance comparison, packaged as a continuous affine map. -/
def kleinComparisonAffine (o q : ℍ) : ℂ →ᴬ[ℝ] ℝ :=
  let A := q.im - o.im
  let B := 2 * (o.im * q.re - q.im * o.re)
  let C := q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2)
  ContinuousAffineMap.const ℝ ℂ (A + C) +
    B • Complex.reCLM.toContinuousAffineMap + (A - C) • Complex.imCLM.toContinuousAffineMap

@[simp] theorem kleinComparisonAffine_apply (o q : ℍ) (w : ℂ) :
    kleinComparisonAffine o q w = kleinDistanceForm o q w := rfl

theorem affineRegion_comparisons (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    affineRegion (fun a : F => kleinComparisonAffine o ((a : Γ) • o)) =
      fullKleinPolyhedron Γ o F := by
  ext w
  simp only [affineRegion, fullKleinPolyhedron, mem_ofPred_eq,
    kleinComparisonAffine_apply, Subtype.forall]

/-- The actual extreme set of the whole-space Dirichlet halfspace intersection is finite,
even before invoking finite area, compactness, or the Klein disk bound. -/
theorem finite_extremePoints_fullKleinPolyhedron (Γ : Subgroup SL(2, ℝ))
    (o : ℍ) (F : Finset Γ) : ((fullKleinPolyhedron Γ o F).extremePoints ℝ).Finite := by
  rw [← affineRegion_comparisons Γ o F]
  exact finite_extremePoints_affineRegion _

/-- The real vertices of the original finite Dirichlet comparison polyhedron.
Circle-boundary (ideal) vertices are retained by this definition. -/
def dirichletVertices (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) : Finset ℂ :=
  (finite_extremePoints_fullKleinPolyhedron Γ o F).toFinset

@[simp] theorem coe_dirichletVertices (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    (dirichletVertices Γ o F : Set ℂ) = (fullKleinPolyhedron Γ o F).extremePoints ℝ := by
  simp [dirichletVertices]

theorem mem_dirichletVertices_iff (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) (w : ℂ) :
    w ∈ dirichletVertices Γ o F ↔ w ∈ (fullKleinPolyhedron Γ o F).extremePoints ℝ := by
  change w ∈ (dirichletVertices Γ o F : Set ℂ) ↔ _
  rw [coe_dirichletVertices]

/-- Exact finite convex-hull recovery for the actual Dirichlet comparison list. -/
theorem convexHull_dirichletVertices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    convexHull ℝ (dirichletVertices Γ o F : Set ℂ) = fullKleinPolyhedron Γ o F := by
  have hcompact : IsCompact (affineRegion
      (fun a : F => kleinComparisonAffine o ((a : Γ) • o))) := by
    rw [affineRegion_comparisons Γ o F]
    exact isCompact_fullKleinPolyhedron Γ hf o F hD
  have hh := convexHull_affineVertices
    (fun a : F => kleinComparisonAffine o ((a : Γ) • o)) hcompact
  simpa only [coe_affineVertices, affineRegion_comparisons, coe_dirichletVertices] using hh

theorem dirichletVertices_norm_le_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (w : ℂ) (hw : w ∈ dirichletVertices Γ o F) : ‖w‖ ≤ 1 := by
  have hmem := (mem_dirichletVertices_iff Γ o F w).mp hw
  simpa only [mem_closedBall, dist_zero_right] using
    fullKleinPolyhedron_subset_disk Γ hf o F hD (extremePoints_subset hmem)

theorem closure_klein_cell_eq_vertex_hull (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    closure (klein '' dirichletCell Γ o) = convexHull ℝ (dirichletVertices Γ o F : Set ℂ) := by
  rw [closure_klein_cell_eq_full Γ hf o F hD, convexHull_dirichletVertices Γ hf o F hD]

theorem klein_cell_eq_disk_vertex_hull (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    klein '' dirichletCell Γ o = ball (0 : ℂ) 1 ∩
      convexHull ℝ (dirichletVertices Γ o F : Set ℂ) := by
  rw [klein_image_cell_full Γ o F hD, convexHull_dirichletVertices Γ hf o F hD]

/-- Every retained point on the actual Euclidean unit circle is an ideal extreme vertex;
strict convexity of the Euclidean disk is used, not the product/sup norm. -/
theorem unit_circle_point_mem_dirichletVertices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (w : ℂ)
    (hw : w ∈ fullKleinPolyhedron Γ o F) (hwn : ‖w‖ = 1) :
    w ∈ dirichletVertices Γ o F := by
  apply (mem_dirichletVertices_iff Γ o F w).mpr
  apply inter_extremePoints_subset_extremePoints_of_subset
    (fullKleinPolyhedron_subset_disk Γ hf o F hD)
  refine ⟨hw, StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : ℂ)
    (by norm_num : (1 : ℝ) ≠ 0) ?_⟩
  simpa only [mem_sphere, dist_zero_right] using hwn

theorem finite_ideal_dirichlet_boundary (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    (fullKleinPolyhedron Γ o F ∩ sphere (0 : ℂ) 1).Finite := by
  apply (dirichletVertices Γ o F).finite_toSet.subset
  rintro w ⟨hw, hwn⟩
  exact unit_circle_point_mem_dirichletVertices Γ hf o F hD w hw
    (by simpa only [mem_sphere, dist_zero_right] using hwn)

end WP.Geometry.HyperbolicDirichlet
