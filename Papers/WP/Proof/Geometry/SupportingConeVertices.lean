import Papers.WP.Proof.Geometry.ActualDirichletSupportingCover

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarVertices

namespace WP.Geometry.PlanarFaces

/-- The closed positive cone spanned by the center-directions to endpoints of a genuine
supporting contact contains no other extreme-vertex direction.  This is the algebraic
sector bridge; it does not assume an angle-order adjacency statement. -/
theorem extreme_in_supporting_cone_is_endpoint {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (i : ι) (hi : (f i).contLinear ≠ 0) (c : ℂ) (hc : c ∈ interior (affineRegion f))
    {a b x : ℂ} (ha : a ∈ affineContact f i) (hb : b ∈ affineContact f i)
    (hx : x ∈ (affineRegion f).extremePoints ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hcone : x - c = s • (a - c) + t • (b - c)) : x = a ∨ x = b := by
  have hfc : f i c < 0 := by
    apply lt_of_le_of_ne (interior_subset hc i)
    intro heq
    exact Set.disjoint_left.mp disjoint_interior_frontier hc
      (affineContact_subset_frontier f i hi ⟨interior_subset hc, heq⟩)
  have hL (w : ℂ) : (f i).contLinear (w - c) = f i w - f i c :=
    (f i).contLinear_map_vsub w c
  have he := congrArg (f i).contLinear hcone
  rw [map_add, map_smul, map_smul, hL x, hL a, hL b, ha.2, hb.2] at he
  change f i x - f i c = s * (0 - f i c) + t * (0 - f i c) at he
  let u := s + t
  have hu0 : 0 < u := by
    by_contra! hu
    have hs0 : s = 0 := by dsimp [u] at hu; linarith
    have ht0 : t = 0 := by dsimp [u] at hu; linarith
    rw [hs0, ht0, zero_smul, zero_smul, add_zero] at hcone
    exact extreme_ne_interior_center _ c hc hx (sub_eq_zero.mp hcone)
  have hu1 : u ≤ 1 := by
    have hfx := hx.1 i
    dsimp [u]
    nlinarith
  have hxrepr : (1 - u) • c + s • a + t • b = x := by
    calc
      _ = c + (s • (a - c) + t • (b - c)) := by
        dsimp only [u]
        rw [sub_smul, add_smul, one_smul, smul_sub, smul_sub]
        abel
      _ = c + (x - c) := by rw [← hcone]
      _ = x := by abel
  have huone : u = 1 := by
    by_contra hne
    have hult : u < 1 := lt_of_le_of_ne hu1 hne
    let y := (s / u) • a + (t / u) • b
    have hweights : s / u + t / u = 1 := by rw [← add_div]; exact div_self hu0.ne'
    have hy : y ∈ affineRegion f := convex_affineRegion f ha.1 hb.1
      (div_nonneg hs hu0.le) (div_nonneg ht hu0.le) hweights
    have hxline : AffineMap.lineMap c y u = x := by
      rw [AffineMap.lineMap_apply_module]
      dsimp only [y]
      have hus : u * (s / u) = s := by field_simp
      have hut : u * (t / u) = t := by field_simp
      rw [smul_add, smul_smul, smul_smul, hus, hut]
      simpa only [add_assoc] using hxrepr
    have hxseg : x ∈ openSegment ℝ c y := hxline ▸ lineMap_mem_openSegment ℝ c y ⟨hu0, hult⟩
    exact extreme_ne_interior_center _ c hc hx (hx.2 (interior_subset hc) hy hxseg).symm
  have hxseg : x ∈ segment ℝ a b := by
    refine ⟨s, t, hs, ht, huone, ?_⟩
    simpa only [huone, sub_self, zero_smul, zero_add] using hxrepr
  rcases (mem_extremePoints_iff_forall_segment.mp hx).2 a ha.1 b hb.1 hxseg with h | h
  exacts [Or.inl h.symm, Or.inr h.symm]

end WP.Geometry.PlanarFaces

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The same positive-cone exclusion at the original actual Dirichlet center and original
supporting comparison.  Endpoint/contact premises are supplied by the proved cover theorem. -/
theorem actual_vertex_in_supporting_cone_is_endpoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : F)
    (hγ : (kleinComparisonAffine o ((γ : Γ) • o)).contLinear ≠ 0) (a b x : ℂ)
    (ha : a ∈ fullKleinPolyhedron Γ o F)
    (hb : b ∈ fullKleinPolyhedron Γ o F)
    (hfa : kleinDistanceForm o ((γ : Γ) • o) a = 0)
    (hfb : kleinDistanceForm o ((γ : Γ) • o) b = 0)
    (hx : x ∈ dirichletVertices Γ o F) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hcone : x - klein o = s • (a - klein o) + t • (b - klein o)) : x = a ∨ x = b := by
  let f : F → ℂ →ᴬ[ℝ] ℝ := fun i => kleinComparisonAffine o ((i : Γ) • o)
  have heq : affineRegion f = fullKleinPolyhedron Γ o F := affineRegion_comparisons Γ o F
  apply PlanarFaces.extreme_in_supporting_cone_is_endpoint f γ hγ (klein o)
    (by rw [heq]; exact klein_center_interior_full Γ o F hD)
    (a := a) (b := b) (x := x) ?_ ?_ ?_ s t hs ht hcone
  · exact ⟨by rw [heq]; exact ha, hfa⟩
  · exact ⟨by rw [heq]; exact hb, hfb⟩
  · rw [heq]
    exact (mem_dirichletVertices_iff Γ o F x).mp hx

end WP.Geometry.HyperbolicDirichlet
