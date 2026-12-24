import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactChord

/-! Interior contact of a true origin support plane occurs only at an
original cubic center. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- A supporting plane touching the roof in a tile's finite interior is
that actual tile's plane. The affine equality follows by testing both
directions of a small segment through the interior point. -/
theorem actual_origin_support_eq_tile_of_interior_contact (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (z : ℍ) (h : ℝ) (a : Vertex (.inl t.val) × R.cusps.lift.group) {q : ℂ}
    (hq : q ∈ interior (finiteOriginKleinAtlasTile t R a))
    (hAll : ∀ u ∈ ball (0:ℂ) 1, finiteOriginKleinRoof t R u ≤ originKleinSupportPlane z h u)
    (hAt : finiteOriginKleinRoof t R q = originKleinSupportPlane z h q) :
    finiteOriginKleinAtlasPlane t R a = originKleinSupportPlane z h := by
  let P := finiteOriginKleinAtlasPlane t R a
  let X := originKleinSupportPlane z h
  let G := finiteOriginKleinTileCorner t R a
  let W := finiteOriginKleinWeight t R
  let Q := kleinTrianglePlane (G 0) (G 1) (G 2) (X (G 0)) (X (G 1)) (X (G 2))
  have hEqQ : Q = X := originKleinSupportPlane_eq_trianglePlane z h _ _ _
    (finiteOriginKleinTileCorner_orient_pos t R a 0).ne'
  have h0 : P q = X q := (finiteOriginKleinRoof_eq_plane t R hN a q (interior_subset hq)).symm.trans hAt
  funext u
  let path (s : ℝ) := (1-s) • q+s • u
  have hPath : Continuous path := by dsimp only [path]; fun_prop
  have hZero : path 0 = q := by simp [path]
  have hNear : path ⁻¹' interior (finiteOriginKleinAtlasTile t R a) ∈ 𝓝 (0:ℝ) :=
    hPath.continuousAt (by simpa only [hZero] using isOpen_interior.mem_nhds hq)
  obtain ⟨r,hr,hInside⟩ := Metric.mem_nhds_iff.mp hNear
  have hSide (s : ℝ) (hs : s ∈ ball (0:ℝ) r) : 0 ≤ s*(X u-P u) := by
    have hv : path s ∈ finiteOriginKleinAtlasTile t R a := interior_subset (hInside hs)
    have hUp : P (path s) ≤ X (path s) := by
      have he := hAll (path s) hv.1
      rwa [finiteOriginKleinRoof_eq_plane t R hN a _ hv] at he
    have hP : P (path s) = (1-s)*P q+s*P u := kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ (by ring)
    have hX : X (path s) = (1-s)*X q+s*X u := by
      rw [←hEqQ]
      exact kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ (by ring)
    rw [hP,hX,h0] at hUp
    linarith only [hUp]
  have hs : r/2 ∈ ball (0:ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    linarith only [hr]
  have hs' : -(r/2) ∈ ball (0:ℝ) r := by
    simpa only [mem_ball,dist_zero_right,norm_neg] using hs
  have ha := (mul_nonneg_iff_of_pos_left (half_pos hr)).mp (hSide (r/2) hs)
  have hb := hSide (-(r/2)) hs'
  rw [neg_mul,neg_nonneg] at hb
  change P u = X u
  apply le_antisymm (sub_nonneg.mp ha)
  by_contra! hBad
  exact hb.not_gt (mul_pos (half_pos hr) (sub_pos.mpr hBad))

/-- If a positive actual site support contacts the interior of a tile,
its physical point is the same atlas cubic center. A folded tile
cannot have such a positive support because its leaf ideal pole has
zero origin decoration. -/
theorem actual_origin_support_interior_contact_is_cubic (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (z : ℍ) (h : ℝ) (hh : 0 < h) (a : Vertex (.inl t.val) × R.cusps.lift.group) {q : ℂ}
    (hq : q ∈ interior (finiteOriginKleinAtlasTile t R a))
    (hAll : ∀ u ∈ ball (0:ℂ) 1, finiteOriginKleinRoof t R u ≤ originKleinSupportPlane z h u)
    (hAt : finiteOriginKleinRoof t R q = originKleinSupportPlane z h q) :
    let B := (a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1
    ∃ (ab : ℝ × ℝ) (y : ℍ), vertexAngles (.inl t.val) a.1 = some ab ∧
      y.re = (Real.sin ab.1/Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      y.im = (Real.sin ab.1/Real.sin (ab.1+ab.2))*Real.sin ab.2 ∧
      z = B • y := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro B
  let P := finiteOriginKleinAtlasPlane t R a
  let X := originKleinSupportPlane z h
  let S := finiteOriginKleinChart t R a.1
  have hP : P = X := actual_origin_support_eq_tile_of_interior_contact t R hN z h a hq hAll hAt
  cases hVertex : vertexAngles (.inl t.val) a.1 with
  | none =>
      let i := R.leafLabels.symm ⟨a.1,hVertex⟩
      have hi : (R.leafLabels i).val = a.1 :=
        congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨a.1,hVertex⟩)
      have hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels i).val := by
        rw [hi]
        exact finiteOriginKleinChart_mk t R a.1
      let r := finiteOriginKleinTileCorner t R a 2
      have hZero : X r = 0 := by
        have hv : P r = finiteOriginKleinWeight t R r := finiteOriginKleinTilePlane_eval t R B 2
        rw [←hP,hv]
        exact actual_finite_translated_folded_corner_weight_zero t R i S hS a.2
      exact ((originKleinSupportPlane_pos z hh r
        (finiteOriginKleinTileCorner_norm t R a 2).le).ne' hZero).elim
  | some ab =>
      have hS := finiteOriginKleinChart_mk t R a.1
      obtain ⟨y,hyr,hyi,hOrig,hPlane⟩ :=
        actual_finite_cubic_tile_plane_eq_support t R a.1 ab hVertex S hS a.2
      let L : LambdaTriple := fun j => finiteOriginScale t.val * vertexLambdas (.inl t.val) a.1 j
      let h' := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • (B • y)).im
      have hY : P = originKleinSupportPlane (B • y) h' := hPlane
      have he : klein z ∈ segment ℝ (klein (B • y)) (klein (B • y)) :=
        originKleinSupportPlane_combo_mem_geodesic_segment (B • y) (B • y) z h' h' h
          hOrig hOrig hh 1 0 zero_le_one le_rfl (by
            intro x
            have hx := congrFun (hP.symm.trans hY) x
            simpa only [one_mul,zero_mul,add_zero] using hx)
      rw [segment_same,mem_singleton_iff] at he
      exact ⟨ab,y,rfl,hyr,hyi,klein_injective he⟩

end WP.V5.Brownian.BC
