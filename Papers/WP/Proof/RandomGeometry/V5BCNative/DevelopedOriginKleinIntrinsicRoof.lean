import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoofSupport

/-! The finite developed roof is an intrinsic function of the complete
origin boundary weights, including the null weights at other cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem finite_origin_weight_nonneg (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (q : ℂ) :
    0 ≤ finiteOriginKleinWeight t R q := by
  unfold finiteOriginKleinWeight originKleinBoundaryWeight
  split_ifs
  · exact (originKleinDecoration_pos _).le
  · exact le_rfl

private theorem actual_origin_affine_combo (a b c : ℝ) (x y : ℂ) (d e : ℝ) (h : d + e = 1) :
    a+b*(d • x+e • y).re+c*(d • x+e • y).im =
      d*(a+b*x.re+c*x.im)+e*(a+b*y.re+c*y.im) := by
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im]
  linear_combination -a*h

private theorem actual_origin_roof_nonneg (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    0 ≤ finiteOriginKleinRoof t R q := by
  obtain ⟨A,hA⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  let P := finiteOriginKleinAtlasPlane t R A
  let G := finiteOriginKleinTileCorner t R A
  have hConv : Convex ℝ {u : ℂ | 0 ≤ P u} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ P (a • x + b • y)
    have hP : P (a • x + b • y) = a * P x + b * P y :=
      kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hab
    rw [hP]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hCorners (j : Fin 3) : 0 ≤ P (G j) := by
    rw [show P (G j) = finiteOriginKleinWeight t R (G j) from
      finiteOriginKleinTilePlane_eval t R _ j]
    exact finite_origin_weight_nonneg t R (G j)
  have hHull : convexHull ℝ (range G) ⊆ {u : ℂ | 0 ≤ P u} :=
    convexHull_min (by rintro _ ⟨j,rfl⟩; exact hCorners j) hConv
  rw [finiteOriginKleinRoof_eq_plane_all t R A q hA]
  exact hHull hA.2

/-- Every actual atlas plane majorizes the complete physical origin
boundary weight, including ideal points with no origin-site lift. -/
theorem actual_finite_origin_weight_le_atlas_plane (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A : Vertex (.inl t.val) × R.cusps.lift.group)
    (q : ℂ) (hq : ‖q‖ = 1) :
    finiteOriginKleinWeight t R q ≤ finiteOriginKleinAtlasPlane t R A q := by
  let Δ := R.cusps.lift.group
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (a : Δ) := C⁻¹ * ((a⁻¹ : Δ) : SL(2, ℝ))
  let P := finiteOriginKleinAtlasPlane t R A
  by_cases h : ∃ a : Δ, originKleinPole (M a) = q
  · obtain ⟨a,rfl⟩ := h
    rw [finiteOriginKleinWeight_at_site t R a]
    exact actual_origin_klein_deck_le_atlas_plane_all t R A a
  · have hZero : finiteOriginKleinWeight t R q = 0 :=
      originKleinBoundaryWeight_off_sites Δ C q (fun a ha => h ⟨a,ha⟩)
    rw [hZero]
    have hClosed : IsClosed {u : ℂ | 0 ≤ P u} :=
      isClosed_le continuous_const (finiteOriginKleinAtlasPlane_continuous t R A)
    have hIncl : ball (0 : ℂ) 1 ⊆ {u : ℂ | 0 ≤ P u} := fun u hu =>
      (actual_origin_roof_nonneg t R u hu).trans
        (finiteOriginKleinAtlasPlane_supports_roof_all t R A u hu)
    have hq' : q ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0),mem_closedBall,dist_zero_right,hq]
    exact closure_minimal hIncl hClosed hq'

/-- Values at one point of affine majorants of the intrinsic physical
origin boundary weight on the whole ideal circle. -/
def originKleinBoundaryMajorantValues (W : ℂ → ℝ) (q : ℂ) : Set ℝ :=
  {x | ∃ a b c : ℝ, x = a+b*q.re+c*q.im ∧
    ∀ u : ℂ, ‖u‖ = 1 → W u ≤ a+b*u.re+c*u.im}

private theorem actual_origin_roof_le_boundary_majorant (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1)
    (a b c : ℝ) (h : ∀ u : ℂ, ‖u‖ = 1 → finiteOriginKleinWeight t R u ≤ a+b*u.re+c*u.im) :
    finiteOriginKleinRoof t R q ≤ a+b*q.re+c*q.im := by
  obtain ⟨A,hA⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  let G := finiteOriginKleinTileCorner t R A
  let P := finiteOriginKleinAtlasPlane t R A
  let F (u : ℂ) := a+b*u.re+c*u.im
  have hCorner (j : Fin 3) : P (G j) ≤ F (G j) := by
    rw [show P (G j) = finiteOriginKleinWeight t R (G j) from
      finiteOriginKleinTilePlane_eval t R _ j]
    exact h _ (finiteOriginKleinTileCorner_norm t R A j)
  have hConv : Convex ℝ {u : ℂ | P u ≤ F u} := by
    intro x hx y hy d e hd he hde
    change P (d • x + e • y) ≤ F (d • x + e • y)
    have hP : P (d • x + e • y) = d * P x + e * P y :=
      kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hde
    have hF : F (d • x + e • y) = d * F x + e * F y :=
      actual_origin_affine_combo a b c x y d e hde
    rw [hP,hF]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hd) (mul_le_mul_of_nonneg_left hy he)
  have hHull : convexHull ℝ (range G) ⊆ {u : ℂ | P u ≤ F u} :=
    convexHull_min (by rintro _ ⟨j,rfl⟩; exact hCorner j) hConv
  rw [finiteOriginKleinRoof_eq_plane_all t R A q hA]
  exact hHull hA.2

/-- The roof is the infimum of the genuine affine majorants of the exact
original boundary data. In particular this intrinsic reconstruction
retains the folded pieces, whose nonorigin ideal corner has zero weight. -/
theorem actual_finite_origin_roof_eq_intrinsic_envelope (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    finiteOriginKleinRoof t R q =
      sInf (originKleinBoundaryMajorantValues (finiteOriginKleinWeight t R) q) := by
  obtain ⟨A,hA⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  let P := finiteOriginKleinAtlasPlane t R A
  have hAffine (u : ℂ) : P 0 + (P 1 - P 0) * u.re + (P Complex.I - P 0) * u.im = P u := by
    simp only [P,finiteOriginKleinAtlasPlane,finiteOriginKleinTilePlane,kleinTrianglePlane,
      orient,cross,Complex.sub_re,Complex.sub_im,
      Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      div_eq_mul_inv]
    ring
  let V := originKleinBoundaryMajorantValues (finiteOriginKleinWeight t R) q
  have hMem : finiteOriginKleinRoof t R q ∈ V := by
    refine ⟨P 0,P 1-P 0,P Complex.I-P 0,?_,fun u hu => ?_⟩
    · rw [hAffine,finiteOriginKleinRoof_eq_plane_all t R A q hA]
    · rw [hAffine]
      exact actual_finite_origin_weight_le_atlas_plane t R A u hu
  have hLower : ∀ x ∈ V, finiteOriginKleinRoof t R q ≤ x := by
    rintro _ ⟨a,b,c,rfl,h⟩
    exact actual_origin_roof_le_boundary_majorant t R q hq a b c h
  exact (le_csInf ⟨_,hMem⟩ hLower).antisymm (csInf_le ⟨_,hLower⟩ hMem)

/-- The actual roof does not depend on how the same physical origin
boundary decoration is developed into finite triangles. -/
theorem actual_finite_origin_roof_eq_of_boundary_weight_eq (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (h : ∀ u : ℂ, ‖u‖ = 1 → finiteOriginKleinWeight t R u = finiteOriginKleinWeight s S u)
    (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    finiteOriginKleinRoof t R q = finiteOriginKleinRoof s S q := by
  rw [actual_finite_origin_roof_eq_intrinsic_envelope t R q hq,
    actual_finite_origin_roof_eq_intrinsic_envelope s S q hq]
  congr 1
  ext x
  constructor
  · rintro ⟨a,b,c,hx,hW⟩
    exact ⟨a,b,c,hx,fun u hu => (h u hu) ▸ hW u hu⟩
  · rintro ⟨a,b,c,hx,hW⟩
    exact ⟨a,b,c,hx,fun u hu => (h u hu).symm ▸ hW u hu⟩

end WP.V5.Brownian.BC
