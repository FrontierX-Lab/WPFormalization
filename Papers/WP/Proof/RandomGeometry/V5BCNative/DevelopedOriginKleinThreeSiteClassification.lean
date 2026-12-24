import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactChord
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactInterior
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicSitesExact
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! An intrinsic support touching three distinct original origin sites
must come from a developed cubic of the same finite surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric EuclideanGeometry
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem ideal_triangle_interior (g : Fin 3 → ℂ)
    (hg : Function.Injective g) (hn : ∀ i, ‖g i‖ = 1) :
    (interior (convexHull ℝ (range g))).Nonempty ∧
      interior (convexHull ℝ (range g)) ⊆ ball (0 : ℂ) 1 := by
  have hCos : Cospherical (range g) := by
    refine ⟨0,1,?_⟩
    rintro _ ⟨j,rfl⟩
    simpa only [dist_zero_right] using hn j
  have hInd := hCos.affineIndependent (Subset.refl _) hg
  have hSpan := hInd.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [Complex.finrank_real_complex])
  refine ⟨interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hSpan,?_⟩
  rw [←interior_closedBall' (0 : ℂ) 1]
  apply interior_mono (convexHull_min ?_ (convex_closedBall (0 : ℂ) 1))
  rintro _ ⟨j,rfl⟩
  rw [mem_closedBall,dist_zero_right,hn j]

private theorem actual_origin_klein_tile_corner_injective (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A : Vertex (.inl t.val) × R.cusps.lift.group) :
    Function.Injective (finiteOriginKleinTileCorner t R A) := by
  let G := finiteOriginKleinTileCorner t R A
  have hO : 0 < orient (G 0) (G 1) (G 2) := finiteOriginKleinTileCorner_orient_pos t R A 0
  have h01 : G 0 ≠ G 1 := fun h => by simp [h,orient] at hO
  have h02 : G 0 ≠ G 2 := fun h => by simp [h,orient] at hO
  have h12 : G 1 ≠ G 2 := fun h => by simp [h,orient] at hO
  intro j k h
  change G j = G k at h
  fin_cases j <;> fin_cases k
  all_goals first
    | rfl
    | exact (h01 h).elim
    | exact (h02 h).elim
    | exact (h12 h).elim
    | exact (h01 h.symm).elim
    | exact (h02 h.symm).elim
    | exact (h12 h.symm).elim

private theorem actual_origin_tile_interior_nonempty (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A : Vertex (.inl t.val) × R.cusps.lift.group) :
    (interior (finiteOriginKleinAtlasTile t R A)).Nonempty := by
  let G := finiteOriginKleinTileCorner t R A
  have hInj : Function.Injective G := actual_origin_klein_tile_corner_injective t R A
  obtain ⟨⟨q,hq⟩,hb⟩ := ideal_triangle_interior G hInj (finiteOriginKleinTileCorner_norm t R A)
  refine ⟨q,?_⟩
  change q ∈ interior (ball (0 : ℂ) 1 ∩ convexHull ℝ (range G))
  rw [interior_inter,isOpen_ball.interior_eq]
  exact ⟨hb hq,hq⟩

set_option maxHeartbeats 1000000 in
-- Contact on the intrinsic ideal triangle is read through the actual roof atlas.
/-- Every support touching three different origin sites recognizes an
original developed cubic center. The sites and all comparisons belong
to the original deck group and the same normalized origin horocycle. -/
theorem actual_origin_three_site_support_is_cubic (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) (h : ℝ) (hh : 0 < h)
    (g : Fin 3 → R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹ * ((e⁻¹:Δ):SL(2, ℝ))
    let X := originKleinSupportPlane z h
    let u (j : Fin 3) := originKleinPole (M (g j))
    Function.Injective u →
    (∀ e : Δ, originKleinDecoration (M e) ≤ X (originKleinPole (M e))) →
    (∀ j : Fin 3, X (u j) = originKleinDecoration (M (g j))) →
    ∃ (A : Vertex (.inl t.val) × Δ) (ab : ℝ × ℝ) (y : ℍ),
      vertexAngles (.inl t.val) A.1 = some ab ∧
      y.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2 ∧
      y.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2 ∧
      z = ((A.2:SL(2, ℝ)) * finiteOriginKleinChart t R A.1) • y := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Δ i C M X u hInj hAll hSite
  let H := convexHull ℝ (range u)
  obtain ⟨⟨q,hq⟩,hBall⟩ := ideal_triangle_interior u hInj
    (fun j => originKleinPole_norm (M (g j)))
  obtain ⟨A,hA⟩ := finiteOriginKleinAtlasTiles_cover t R q (hBall hq)
  let T := finiteOriginKleinAtlasTile t R A
  let G := finiteOriginKleinTileCorner t R A
  let P := finiteOriginKleinAtlasPlane t R A
  have hClosure : q ∈ closure (interior T) := by
    rw [(finiteOriginKleinAtlasTile_convex t R A).closure_interior_eq_closure_of_nonempty_interior
      (actual_origin_tile_interior_nonempty t R A)]
    exact subset_closure hA
  obtain ⟨r,hrH,hrT⟩ := mem_closure_iff.mp hClosure (interior H) isOpen_interior hq
  have hDom := actual_origin_support_plane_dominates_roof t R hN z h hh hAll
  have hG (j : Fin 3) : X (u j) ≤ P (u j) := by
    rw [hSite j]
    exact actual_origin_klein_deck_le_atlas_plane t R hN A (g j)
  have hX (x y : ℂ) (a b : ℝ) (hab : a + b = 1) :
      X (a • x + b • y) = a*X x+b*X y := by
    have hAux := originKleinSupportPlane_eq_trianglePlane z h (-Complex.I) 1 Complex.I
      (by norm_num [orient,cross])
    change kleinTrianglePlane (-Complex.I) 1 Complex.I (X (-Complex.I)) (X 1) (X Complex.I) = X
      at hAux
    rw [←hAux]
    exact kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hab
  have hP (x y : ℂ) (a b : ℝ) (hab : a + b = 1) :
      P (a • x + b • y) = a*P x+b*P y := by
    exact kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hab
  have hConv : Convex ℝ {p : ℂ | X p ≤ P p} := by
    intro x hx y hy a b ha hb hab
    change X (a • x + b • y) ≤ P (a • x + b • y)
    rw [hX x y a b hab,hP x y a b hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hHull : H ⊆ {p : ℂ | X p ≤ P p} :=
    convexHull_min (fun x ⟨j,hj⟩ => hj ▸ hG j) hConv
  have hContact : finiteOriginKleinRoof t R r = X r := by
    apply le_antisymm (hDom r (hBall hrH))
    rw [finiteOriginKleinRoof_eq_plane t R hN A r (interior_subset hrT)]
    exact hHull (interior_subset hrH)
  obtain ⟨ab,y,hv,hyR,hyI,hz⟩ :=
    actual_origin_support_interior_contact_is_cubic t R hN z h hh A hrT hDom hContact
  exact ⟨A,ab,y,hv,hyR,hyI,hz⟩

/-- The original cubic centers are exactly the points with three distinct
active sites in the actual origin horocycle orbit. -/
theorem actual_origin_cubic_center_iff_three_nearest_sites (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹ * ((e⁻¹:Δ):SL(2, ℝ))
    (∃ (A : Vertex (.inl t.val) × Δ) (ab : ℝ × ℝ) (y : ℍ),
      vertexAngles (.inl t.val) A.1 = some ab ∧
      y.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2 ∧
      y.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2 ∧
      z = ((A.2:SL(2, ℝ)) * finiteOriginKleinChart t R A.1) • y) ↔
    ∃ (h : ℝ) (g : Fin 3 → Δ), 0 < h ∧
      Function.Injective (fun j => originKleinPole (M (g j))) ∧
      (∀ e : Δ, h ≤ 1 / (M e • z).im) ∧ ∀ j, 1 / (M (g j) • z).im = h := by
  intro Δ i C M
  constructor
  · rintro ⟨⟨v,d⟩,ab,y,hv,hyR,hyI,hz⟩
    obtain ⟨y',h,hy'R,hy'I,hPos,hAll,hEq⟩ :=
      actual_finite_cubic_exactly_three_site_poles t R hN v ab hv d
    have he : y' = y := UpperHalfPlane.ext (Complex.ext (hy'R.trans hyR.symm) (hy'I.trans hyI.symm))
    rw [←he] at hz
    let G := finiteOriginKleinTileCorner t R (v,d)
    have hSite (j : Fin 3) : ∃ e : Δ, originKleinPole (M e) = G j :=
      actual_finite_klein_decorated_corner_has_site t R v d j (Or.inr (by simp [hv]))
    choose g hg using hSite
    refine ⟨h,g,hPos,?_,?_,?_⟩
    · intro j k h
      apply actual_origin_klein_tile_corner_injective t R (v,d)
      exact (hg j).symm.trans (h.trans (hg k))
    · intro e
      rw [hz]
      exact hAll e
    · intro j
      rw [hz]
      exact (hEq (g j)).mpr ⟨j,hg j⟩
  · rintro ⟨h,g,hh,hInj,hAll,hEq⟩
    exact actual_origin_three_site_support_is_cubic t R hN z h hh g hInj
      (fun e => (originKleinDecoration_le_support_iff (M e) z hh).mpr (hAll e))
      (fun j => (originKleinSupportPlane_eq_decoration_iff (M (g j)) z hh).mpr (hEq j))

/-- The nearest physical ideal poles of the original origin cusp orbit. -/
def actualOriginNearestSitePoles (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) : Set ℂ :=
  let Δ := R.cusps.lift.group
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (e : Δ) := C⁻¹ * ((e⁻¹:Δ):SL(2, ℝ))
  {u | ∃ a : Δ, originKleinPole (M a) = u ∧ ∀ b : Δ, 1 / (M a • z).im ≤ 1 / (M b • z).im}

/-- At an original cubic center, the intrinsic nearest-site poles
recover exactly the vertices of its original developed ideal triangle. -/
theorem actual_origin_cubic_center_recovers_corner_set (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (A : Vertex (.inl t.val) × R.cusps.lift.group) (ab : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) A.1 = some ab) (y : ℍ)
    (hyR : y.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2)
    (hyI : y.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2) :
    actualOriginNearestSitePoles t R (((A.2 : SL(2, ℝ)) * finiteOriginKleinChart t R A.1) • y) =
      range (finiteOriginKleinTileCorner t R A) := by
  let Δ := R.cusps.lift.group
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (e : Δ) := C⁻¹ * ((e⁻¹:Δ):SL(2, ℝ))
  let G := finiteOriginKleinTileCorner t R A
  let z := ((A.2 : SL(2, ℝ)) * finiteOriginKleinChart t R A.1) • y
  obtain ⟨y',h,hy'R,hy'I,_,hAll,hEq⟩ :=
    actual_finite_cubic_exactly_three_site_poles t R hN A.1 ab hv A.2
  have hy : y' = y := UpperHalfPlane.ext (Complex.ext (hy'R.trans hyR.symm) (hy'I.trans hyI.symm))
  rw [hy] at hAll hEq
  have hMin (j : Fin 3) : ∃ e : Δ, originKleinPole (M e) = G j ∧ (1 / (M e • z).im) = h := by
    obtain ⟨e,he⟩ := actual_finite_klein_decorated_corner_has_site t R A.1 A.2 j
      (Or.inr (by simp [hv]))
    exact ⟨e,he,(hEq e).mpr ⟨j,he⟩⟩
  ext u
  change (∃ a : Δ, originKleinPole (M a) = u ∧ ∀ b : Δ, 1 / (M a • z).im ≤ 1 / (M b • z).im) ↔
    u ∈ range G
  constructor
  · rintro ⟨a,ha,hMinA⟩
    obtain ⟨b,_,hb⟩ := hMin 0
    have he : 1 / (M a • z).im = h := (hb ▸ hMinA b).antisymm (hAll a)
    obtain ⟨j,hj⟩ := (hEq a).mp he
    exact ⟨j,hj.symm.trans ha⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨a,ha,he⟩ := hMin j
    exact ⟨a,ha,fun b => he.symm ▸ hAll b⟩

/-- Intrinsic cubic center recovery has no ambiguity in the original
developed atlas. This retains the exact original tile and deck translate. -/
theorem actual_origin_cubic_center_recovers_atlas_index (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (A B : Vertex (.inl t.val) × R.cusps.lift.group) (ab ab' : ℝ × ℝ)
    (hA : vertexAngles (.inl t.val) A.1 = some ab)
    (hB : vertexAngles (.inl t.val) B.1 = some ab') (y y' : ℍ)
    (hyR : y.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2)
    (hyI : y.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2)
    (hy'R : y'.re = (Real.sin ab'.1 / Real.sin (ab'.1 + ab'.2)) * Real.cos ab'.2)
    (hy'I : y'.im = (Real.sin ab'.1 / Real.sin (ab'.1 + ab'.2)) * Real.sin ab'.2)
    (he : ((A.2 : SL(2, ℝ)) * finiteOriginKleinChart t R A.1) • y =
      ((B.2 : SL(2, ℝ)) * finiteOriginKleinChart t R B.1) • y') :
    A = B := by
  have hGA := actual_origin_cubic_center_recovers_corner_set t R hN A ab hA y hyR hyI
  have hGB := actual_origin_cubic_center_recovers_corner_set t R hN B ab' hB y' hy'R hy'I
  rw [he,hGB] at hGA
  have hTile : finiteOriginKleinAtlasTile t R A = finiteOriginKleinAtlasTile t R B := by
    change ball (0:ℂ) 1 ∩ convexHull ℝ (range (finiteOriginKleinTileCorner t R A)) =
      ball (0:ℂ) 1 ∩ convexHull ℝ (range (finiteOriginKleinTileCorner t R B))
    rw [hGA]
  by_contra hne
  have hDisjoint := finiteOriginKleinAtlasTiles_interiors_disjoint t R hne
  obtain ⟨q,hq⟩ := actual_origin_tile_interior_nonempty t R A
  exact Set.disjoint_left.mp hDisjoint hq (hTile ▸ hq)

end WP.V5.Brownian.BC
