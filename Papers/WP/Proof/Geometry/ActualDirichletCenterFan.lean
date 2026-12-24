import Papers.WP.Proof.Geometry.CenterTriangleSectors

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.CenterFans WP.Geometry.CircularSectors

namespace WP.Geometry.HyperbolicDirichlet

def dirichletKleinFanTriangle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Set ℂ :=
  centerTriangle (klein o) (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))

/-- The actual closed hyperbolic triangle, retaining finite and ideal boundary vertices. -/
def dirichletCenterFanTriangle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Set ℍ :=
  klein ⁻¹' dirichletKleinFanTriangle Γ o F hD i

theorem dirichletKleinFanTriangle_subset_full (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    dirichletKleinFanTriangle Γ o F hD i ⊆ fullKleinPolyhedron Γ o F := by
  apply convexHull_min _ (convex_fullKleinPolyhedron Γ o F)
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact interior_subset (klein_center_interior_full Γ o F hD)
  · exact (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1
  · exact (orderedDirichletVertex_mem_extremePoints Γ o F hD _).1

/-- The genuine whole PF, including its ideal vertices, is covered by the actual center fan.
A maximal actual ray point on the proved full frontier supplies the relevant edge. -/
theorem fullKleinPolyhedron_eq_center_fan (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    fullKleinPolyhedron Γ o F = ⋃ i, dirichletKleinFanTriangle Γ o F hD i := by
  apply Subset.antisymm _ (iUnion_subset (dirichletKleinFanTriangle_subset_full Γ o F hD))
  intro x hx
  have hn := three_le_dirichletVertices_card Γ hf o F hD
  by_cases he : x = klein o
  · refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
    rw [he]
    exact subset_convexHull ℝ _ (by simp)
  obtain ⟨r, hr, hfront, hmax⟩ := exists_actual_dirichlet_ray_frontier Γ hf o F hD
    (x - klein o) (sub_ne_zero.mpr he)
  have h1 : 1 ≤ r := hmax 1 (by simpa only [one_smul, add_sub_cancel] using hx)
  rw [frontier_eq_cyclic_neighbour_chords Γ hf o F hD] at hfront
  obtain ⟨i, hi⟩ := mem_iUnion.mp hfront
  refine mem_iUnion.mpr ⟨i, (mem_centerTriangle_iff _ _ _ _).mpr ⟨_, hi, ?_⟩⟩
  refine ⟨1 - r⁻¹, r⁻¹, sub_nonneg.mpr ((inv_le_one₀ hr).mpr h1),
    inv_nonneg.mpr hr.le, by ring, ?_⟩
  rw [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    ← add_assoc, ← add_smul]
  have hcoef : 1 - r⁻¹ + r⁻¹ = 1 := by ring
  rw [hcoef, one_smul]
  abel

theorem dirichletCell_eq_klein_preimage_full (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    dirichletCell Γ o = klein ⁻¹' fullKleinPolyhedron Γ o F := by
  ext z
  rw [hD]
  exact forall₂_congr fun a _ => dist_le_iff_klein_halfplane o (a • o) z

theorem dirichletCell_eq_center_fan (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    dirichletCell Γ o = ⋃ i, dirichletCenterFanTriangle Γ o F hD i := by
  rw [dirichletCell_eq_klein_preimage_full Γ o F hD,
    fullKleinPolyhedron_eq_center_fan Γ hf o F hD, preimage_iUnion]
  rfl

theorem dirichlet_fan_direction_interval (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (x : ℂ)
    (hx : x ∈ dirichletKleinFanTriangle Γ o F hD i) (hxc : x ≠ klein o) :
    cyclicKeyInterval (fun j => (orderedDirichletVertex Γ o F hD j - klein o).arg)
      i (x - klein o).arg := by
  have ha := ordered_vertex_ne_center Γ o F hD i
  have hb := ordered_vertex_ne_center Γ o F hD
    (finRotate (dirichletVertices Γ o F).card i)
  have hpos := cyclic_neighbour_ratio_im_pos Γ hf o F hD i
  have hc := centerTriangle_direction_cone _ _ _ _ hx
  have hs := (mem_properCircularSector_iff_positiveCone _ _ _ ha (sub_ne_zero.mpr hxc) hpos).mpr hc
  exact (properSector_iff_principalCircularInterval _ _ _ ha hb (sub_ne_zero.mpr hxc) hpos).mp hs

/-- Different closed fan triangles intersect only on the original center-to-vertex lines.
No finite-endpoint restriction or assumed interior disjointness is used. -/
theorem dirichlet_fan_inter_subset_radials (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i j : Fin (dirichletVertices Γ o F).card) (hij : i ≠ j) :
    dirichletKleinFanTriangle Γ o F hD i ∩ dirichletKleinFanTriangle Γ o F hD j ⊆
      ⋃ k, radialLine (klein o) (orderedDirichletVertex Γ o F hD k) := by
  rintro x ⟨hi, hj⟩
  have hn := three_le_dirichletVertices_card Γ hf o F hD
  by_cases hxc : x = klein o
  · refine mem_iUnion.mpr ⟨i, ?_⟩
    simp [radialLine, hxc]
  have ha := cyclic_interval_overlap (by omega : 2 ≤ (dirichletVertices Γ o F).card)
    _ (orderedDirichletVertex_arg_strictMono Γ o F hD) i j hij (x - klein o).arg
    (dirichlet_fan_direction_interval Γ hf o F hD i x hi hxc)
    (dirichlet_fan_direction_interval Γ hf o F hD j x hj hxc)
  rcases ha with ha | ha | ha | ha
  all_goals
    apply mem_iUnion.mpr
    refine ⟨_, radialLine_mem_of_arg_eq _ _ x (ordered_vertex_ne_center Γ o F hD _) ha⟩

end WP.Geometry.HyperbolicDirichlet
