import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedEdge

/-! A two-site closest-origin tie contacts the real roof along the whole
hyperbolic chord of the two ideal sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem origin_support_from_weight_at_actual_corner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) (h : ℝ) (hh : 0 < h)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : R.cusps.lift.group) := C⁻¹*((e⁻¹:R.cusps.lift.group):SL(2,ℝ))
    (∀ e : R.cusps.lift.group, originKleinDecoration (M e) ≤
      originKleinSupportPlane z h (originKleinPole (M e))) →
    let q := finiteOriginKleinTileCorner t R a j
    finiteOriginKleinWeight t R q ≤ originKleinSupportPlane z h q := by
  intro i C M hAll q
  let S := finiteOriginKleinChart t R a.1
  by_cases hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) a.1).isSome
  · obtain ⟨e,he⟩ := actual_finite_klein_decorated_corner_has_site t R a.1 a.2 j hj
    change originKleinPole (M e) = q at he
    rw [←he,finiteOriginKleinWeight_at_site t R e]
    exact hAll e
  · push Not at hj
    have hV : IsLeaf (.inl t.val) a.1 := by
      cases hv : vertexAngles (.inl t.val) a.1 with
      | none => exact hv
      | some uv => simp [hv] at hj
    let n := R.leafLabels.symm ⟨a.1,hV⟩
    have hn : (R.leafLabels n).val = a.1 :=
      congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨a.1,hV⟩)
    have hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels n).val := by
      rw [hn]
      exact finiteOriginKleinChart_mk t R a.1
    have hNorm : ‖q‖ ≤ 1 := (finiteOriginKleinTileCorner_norm t R a j).le
    have hZero : finiteOriginKleinWeight t R q = 0 := by
      dsimp only [q]
      rw [hj.1]
      exact actual_finite_translated_folded_corner_weight_zero t R n S hS a.2
    rw [hZero]
    exact (originKleinSupportPlane_pos z hh q hNorm).le

private theorem origin_support_plane_combo (z : ℍ) (h : ℝ)
    (u v : ℂ) (a b : ℝ) (hab : a+b = 1) :
    originKleinSupportPlane z h (a • u+b • v) =
      a*originKleinSupportPlane z h u+b*originKleinSupportPlane z h v := by
  simp only [originKleinSupportPlane,Complex.star_def,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,div_eq_mul_inv]
  linear_combination -(kleinDenom z*z.im⁻¹*h⁻¹)*hab

/-- A true origin site comparison controls the entire actual roof, including
folded tiles whose other cusp has zero origin weight. -/
theorem actual_origin_support_plane_dominates_roof (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) (h : ℝ) (hh : 0 < h) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : R.cusps.lift.group) := C⁻¹*((e⁻¹:R.cusps.lift.group):SL(2,ℝ))
    (∀ e : R.cusps.lift.group, originKleinDecoration (M e) ≤
      originKleinSupportPlane z h (originKleinPole (M e))) →
    ∀ q ∈ ball (0:ℂ) 1, finiteOriginKleinRoof t R q ≤ originKleinSupportPlane z h q := by
  intro i C M hAll q hq
  let X := originKleinSupportPlane z h
  obtain ⟨a,ha⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  let G := finiteOriginKleinTileCorner t R a
  let W := finiteOriginKleinWeight t R
  let P := finiteOriginKleinAtlasPlane t R a
  have hW (j : Fin 3) : W (G j) ≤ X (G j) :=
    origin_support_from_weight_at_actual_corner t R z h hh a j hAll
  have hA : orient (G 0) (G 1) (G 2) ≠ 0 := (finiteOriginKleinTileCorner_orient_pos t R a 0).ne'
  let Q := kleinTrianglePlane (G 0) (G 1) (G 2) (X (G 0)) (X (G 1)) (X (G 2))
  have hEq : Q = X := originKleinSupportPlane_eq_trianglePlane z h _ _ _ hA
  have hP (j : Fin 3) : P (G j) ≤ Q (G j) := by
    rw [hEq]
    exact (finiteOriginKleinTilePlane_eval t R _ j).trans_le (hW j)
  have he := kleinTrianglePlane_le_on_hull (G 0) (G 1) (G 2) (G 0) (G 1) (G 2)
    (W (G 0)) (W (G 1)) (W (G 2)) (X (G 0)) (X (G 1)) (X (G 2)) (hP 0) (hP 1) (hP 2)
  rw [finiteOriginKleinRoof_eq_plane t R hN a q ha]
  have hqA := ha
  rw [finiteOriginKleinAtlasTile_eq_three_corners t R a 0] at hqA
  change P q ≤ X q
  rw [←hEq]
  exact he q hqA.2

/-- Two original active sites give equality of the true support plane and
the actual roof throughout the finite part of their common ideal chord. -/
theorem actual_origin_roof_contact_on_active_ideal_chord (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) (h : ℝ) (hh : 0 < h)
    (a b : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : R.cusps.lift.group) := C⁻¹*((e⁻¹:R.cusps.lift.group):SL(2,ℝ))
    let X := originKleinSupportPlane z h
    let u := originKleinPole (M a)
    let v := originKleinPole (M b)
    (∀ e : R.cusps.lift.group, originKleinDecoration (M e) ≤ X (originKleinPole (M e))) →
    X u = originKleinDecoration (M a) → X v = originKleinDecoration (M b) →
    ∀ q ∈ ball (0:ℂ) 1, q ∈ segment ℝ u v → finiteOriginKleinRoof t R q = X q := by
  intro i C M X u v hAll hu hv q hq hqS
  apply le_antisymm (actual_origin_support_plane_dominates_roof t R hN z h hh hAll q hq)
  obtain ⟨c,hc⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  let P := finiteOriginKleinAtlasPlane t R c
  have huL : X u ≤ P u := by
    rw [hu]
    exact actual_origin_klein_deck_le_atlas_plane t R hN c a
  have hvL : X v ≤ P v := by
    rw [hv]
    exact actual_origin_klein_deck_le_atlas_plane t R hN c b
  obtain ⟨s,t',hs,ht,hst,he⟩ := hqS
  rw [finiteOriginKleinRoof_eq_plane t R hN c q hc,←he]
  change X (s • u+t' • v) ≤ P (s • u+t' • v)
  have hX : X (s • u+t' • v) = s*X u+t'*X v := origin_support_plane_combo z h u v s t' hst
  have hP : P (s • u+t' • v) = s*P u+t'*P v :=
    kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hst
  rw [hX,hP]
  exact add_le_add (mul_le_mul_of_nonneg_left huL hs) (mul_le_mul_of_nonneg_left hvL ht)

/-- An actual finite origin support dominates every original tile corner.
This includes the folded null corner, which has no origin-site label. -/
theorem actual_origin_support_plane_corner_ge_weight (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) (h : ℝ) (hh : 0 < h)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : R.cusps.lift.group) := C⁻¹*((e⁻¹:R.cusps.lift.group):SL(2,ℝ))
    (∀ e : R.cusps.lift.group, originKleinDecoration (M e) ≤
      originKleinSupportPlane z h (originKleinPole (M e))) →
    let q := finiteOriginKleinTileCorner t R a j
    finiteOriginKleinWeight t R q ≤ originKleinSupportPlane z h q :=
  origin_support_from_weight_at_actual_corner t R z h hh a j


end WP.V5.Brownian.BC
