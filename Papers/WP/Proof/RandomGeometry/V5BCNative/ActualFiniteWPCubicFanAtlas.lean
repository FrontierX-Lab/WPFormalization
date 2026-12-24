import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinThreeSiteClassification
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleCorners
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientSideGluing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedSideInvolution

/-! The true positive quotient fan of an original finite development and its
literal cubic model have the same ideal corners in the same cyclic order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot

theorem actual_finite_wp_injective_positive_corners (u : Fin 3 → ℂ)
    (h : 0 < orient (u 0) (u 1) (u 2)) : Function.Injective u := by
  have h01 : u 0 ≠ u 1 := fun hu => by simp [hu,orient] at h
  have h02 : u 0 ≠ u 2 := fun hu => by simp [hu,orient] at h
  have h12 : u 1 ≠ u 2 := fun hu => by simp [hu,orient] at h
  intro j k he
  fin_cases j <;> fin_cases k
  all_goals first
    | rfl
    | exact (h01 he).elim
    | exact (h02 he).elim
    | exact (h12 he).elim
    | exact (h01 he.symm).elim
    | exact (h02 he.symm).elim
    | exact (h12 he.symm).elim

private theorem actual_finite_wp_positive_nearest_sets_eq (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) :
    actualOriginNearestSitePoles t R z = actualOriginNearestPoles R.cusps.lift.group
      (R.cusps.atlas.scaling (R.cusps.labels (Fin.last (t.val.1.numLeaves + 1)))) z := by
  ext p
  constructor
  · rintro ⟨g,hg,hmin⟩
    exact ⟨g,hg.symm,hmin⟩
  · rintro ⟨g,hg,hmin⟩
    exact ⟨g,hg.symm,hmin⟩

set_option maxHeartbeats 1000000 in
-- The two cyclic triples both use the same exact nearest-site support and atlas lift.
/-- Every true positive original fan triangle is a literal lift of one cubic
of the same finite BC development, up to the cyclic starting corner. -/
theorem exists_actual_finite_wp_positive_fan_cubic_atlas (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (p : ActualOriginPositiveFanCell R.cusps (Fin.last (t.val.1.numLeaves + 1))) :
    ∃ (v : Vertex (.inl t.val)) (d : R.cusps.lift.group) (r : Fin 3) (ab : ℝ × ℝ) (y : ℍ),
      vertexAngles (.inl t.val) v = some ab ∧
      y.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2 ∧
      y.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2 ∧
      actualOriginPositiveCenterLift R.cusps (Fin.last (t.val.1.numLeaves + 1)) p.1 =
        ((d : SL(2, ℝ)) * finiteOriginKleinChart t R v) • y ∧
      ∀ k, finiteOriginKleinTileCorner t R (v,d) (k + r) =
        actualOriginQuotientFanVertex R.cusps (Fin.last (t.val.1.numLeaves + 1)) (.inl p) k := by
  let S := R.cusps
  let i := Fin.last (t.val.1.numLeaves + 1)
  let Γ := S.lift.group
  let P := S.atlas.scaling (S.labels i)
  let z := actualOriginPositiveCenterLift S i p.1
  let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
  let V := actualOriginQuotientFanVertex S i (.inl p)
  have hOre : 0 < orient (V 0) (V 1) (V 2) := by
    have h := (actual_origin_lifted_fan_vertex_geometry S i (.inl p,1)).2
    simpa only [actual_origin_lifted_base_vertex_eq] using h
  have hVN (k : Fin 3) : V k ∈ actualOriginNearestPoles Γ P z := by
    have h := p.2.property.2
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hVN' (k : Fin 3) : ∃ g : Γ, V k = originKleinPole (M g) ∧
      ∀ l : Γ, 1 / (M g • z).im ≤ 1 / (M l • z).im := hVN k
  choose g hg hmin using hVN'
  let H : ℝ := 1 / (M (g 0) • z).im
  have hH : 0 < H := one_div_pos.mpr (M (g 0) • z).im_pos
  have hG : Function.Injective (fun k => originKleinPole (M (g k))) := by
    intro j k h
    apply actual_finite_wp_injective_positive_corners V hOre
    exact (hg j).trans (h.trans (hg k).symm)
  have hMin : ∀ l : Γ, H ≤ 1 / (M l • z).im := hmin 0
  have hEq (k : Fin 3) : 1 / (M (g k) • z).im = H :=
    (hmin k (g 0)).antisymm (hMin (g k))
  obtain ⟨A,ab,y,hV,hyR,hyI,hz⟩ :=
    (actual_origin_cubic_center_iff_three_nearest_sites t R hN z).mpr ⟨H,g,hH,hG,hMin,hEq⟩
  have hSet := actual_origin_cubic_center_recovers_corner_set t R hN A ab hV y hyR hyI
  rw [←hz,actual_finite_wp_positive_nearest_sets_eq] at hSet
  let U := finiteOriginKleinTileCorner t R A
  have hOrU : 0 < orient (U 0) (U 1) (U 2) := finiteOriginKleinTileCorner_orient_pos t R A 0
  have hSub : range V ⊆ range U := by
    rintro _ ⟨k,rfl⟩
    rw [←hSet]
    exact hVN k
  have hCardU : (range U).ncard = 3 := by
    rw [Set.ncard_range_of_injective (actual_finite_wp_injective_positive_corners U hOrU),
      Nat.card_fin]
  have hCardV : (range V).ncard = 3 := by
    rw [Set.ncard_range_of_injective (actual_finite_wp_injective_positive_corners V hOre),
      Nat.card_fin]
  have hRange : range V = range U := by
    apply Set.eq_of_subset_of_ncard_le hSub _ (Set.finite_range U)
    rw [hCardU,hCardV]
  have hFinRange (W : Fin 3 → ℂ) : range W = {W 0,W 1,W 2} := by
    ext y₀
    constructor
    · rintro ⟨k,rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact mem_range_self 0
      · exact mem_range_self 1
      · exact mem_range_self 2
  have hHull : convexHull ℝ ({U 0,U 1,U 2} : Set ℂ) = convexHull ℝ {V 0,V 1,V 2} := by
    rw [←hFinRange U,←hFinRange V,hRange]
  rcases actual_origin_equal_oriented_triangle_hulls_cyclic _ _ _ _ _ _ hOrU hOre hHull with
    h | h | h
  · refine ⟨A.1,A.2,0,ab,y,hV,hyR,hyI,hz,?_⟩
    intro k
    fin_cases k
    · exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.symm
  · refine ⟨A.1,A.2,1,ab,y,hV,hyR,hyI,hz,?_⟩
    intro k
    fin_cases k
    · exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.symm
  · refine ⟨A.1,A.2,2,ab,y,hV,hyR,hyI,hz,?_⟩
    intro k
    fin_cases k
    · exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.symm

end WP.V5.Brownian.BC.FiniteForestGeometry
