import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSupportSegment

/-! The actual geodesic segment joining adjacent cubic points is on the true
Voronoï frontier of their two shared original origin sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

theorem actual_finite_klein_decorated_corner_has_site (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (d : R.cusps.lift.group)
    (j : Fin 3) (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    ∃ a : R.cusps.lift.group, originKleinPole (C⁻¹*((a⁻¹:R.cusps.lift.group):SL(2,ℝ))) =
      finiteOriginKleinTileCorner t R (v,d) j := by
  intro i C
  let Δ := R.cusps.lift.group
  let S := finiteOriginKleinChart t R v
  obtain ⟨U,b,hU,hPole,_⟩ := actual_finite_origin_site_klein_corner t R v j hj
  let M := C⁻¹*((b⁻¹:Δ):SL(2,ℝ))
  let a := d*b
  have hMk : (QuotientGroup.mk U:PSL2) = QuotientGroup.mk (S*triangleCornerSL j) := by
    rw [QuotientGroup.mk_mul,finiteOriginKleinChart_mk,triangleCornerSL_mk]
    exact hU
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_eq_norm]
  have hBase : originKleinPole M =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner j) := by
    rw [show originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U) Complex.I from hPole,
      slKleinAction_eq_of_mk_eq_closed _ _ hMk hI,
      slKleinAction_mul_closed _ _ hI,triangleCornerSL_klein_I]
  have hM : M*(d:SL(2,ℝ))⁻¹ = C⁻¹*((a⁻¹:Δ):SL(2,ℝ)) := by
    simp only [M,a,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,mul_assoc]
  have hq : triangleKleinCorner j ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
  refine ⟨a,?_⟩
  rw [←hM,originKleinPole_precompose,hBase]
  exact (slKleinAction_mul_closed _ _ hq).symm

/-- The true geodesic between the two original trivalent points is exactly
the locus where their two shared original sites are jointly maximal against
the entire original deck group. This is the physical Klein chord. -/
theorem actual_adjacent_cubic_red_edge_eq_voronoi (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (a : R.cusps.lift.group) := C⁻¹*((a⁻¹:R.cusps.lift.group):SL(2,ℝ))
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let D := (d:SL(2,ℝ))*finiteOriginKleinChart t R w
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    let q := Real.sin ef.1 / Real.sin (ef.1+ef.2)
    ∃ (z y : ℍ) (a b : R.cusps.lift.group),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      y.re = q*Real.cos ef.2 ∧ y.im = q*Real.sin ef.2 ∧
      originKleinPole (M a) = finiteOriginKleinTileCorner t R (v,d) j ∧
      originKleinPole (M b) = finiteOriginKleinTileCorner t R (v,d) (j+1) ∧
      originKleinPole (M a) ≠ originKleinPole (M b) ∧
      ∀ u : ℍ, klein u ∈ segment ℝ (klein (B • z)) (klein (D • y)) ↔
        (M a • u).im = (M b • u).im ∧ ∀ e : R.cusps.lift.group, (M e • u).im ≤ (M a • u).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro i C M B D p q
  let S := finiteOriginKleinChart t R v
  let T := finiteOriginKleinChart t R w
  let G := finiteOriginKleinTileCorner t R (v,d)
  let H := finiteOriginKleinTileCorner t R (w,d)
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let Q := finiteOriginKleinAtlasPlane t R (w,d)
  let W := finiteOriginKleinWeight t R
  have hS := finiteOriginKleinChart_mk t R v
  have hT := finiteOriginKleinChart_mk t R w
  obtain ⟨z,hzr,hzi,h₀,hP⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV S hS d
  obtain ⟨y,hyr,hyi,h₁,hQ⟩ := actual_finite_cubic_tile_plane_eq_support t R w ef hW T hT d
  let L : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) v i
  let K : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) w i
  let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • (B • z)).im
  let h' := cubicOriginHeight K 2/((D*triangleCornerSL 2)⁻¹ • (D • y)).im
  have hEqP : P = originKleinSupportPlane (B • z) h := hP
  have hEqQ : Q = originKleinSupportPlane (D • y) h' := hQ
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
    S T (d:SL(2,ℝ)) hS hT
  have hOne : G j = H (k+1) := hSeam.1
  have hTwo : G (j+1) = H k := hSeam.2.1
  obtain ⟨a,ha⟩ := actual_finite_klein_decorated_corner_has_site t R v d j (.inr (by simp [hV]))
  obtain ⟨b,hb⟩ := actual_finite_klein_decorated_corner_has_site t R v d (j+1) (.inr (by simp [hV]))
  change originKleinPole (M a) = G j at ha
  change originKleinPole (M b) = G (j+1) at hb
  have hNe : originKleinPole (M a) ≠ originKleinPole (M b) := by
    rw [ha,hb]
    intro hEqual
    have hPos := finiteOriginKleinTileCorner_orient_pos t R (v,d) j
    change 0 < orient (G j) (G (j+1)) (G (j+2)) at hPos
    rw [hEqual,orient] at hPos
    simp at hPos
  have hValP (i : Fin 3) : P (G i) = W (G i) := finiteOriginKleinTilePlane_eval t R B i
  have hValQ (i : Fin 3) : Q (H i) = W (H i) := finiteOriginKleinTilePlane_eval t R D i
  have hDec (e : R.cusps.lift.group) : W (originKleinPole (M e)) = originKleinDecoration (M e) :=
    finiteOriginKleinWeight_at_site t R e
  refine ⟨z,y,a,b,hzr,hzi,hyr,hyi,ha,hb,hNe,fun u => ?_⟩
  constructor
  · intro hu
    obtain ⟨s,α,β,hs,hα,hβ,hβα,hMix⟩ := originKleinSupportPlane_geodesic_segment (B • z) (D • y) u h h'
      h₀ h₁ hu
    have hAll (e : R.cusps.lift.group) :
        originKleinDecoration (M e) ≤ originKleinSupportPlane u s (originKleinPole (M e)) := by
      have e₀ : originKleinDecoration (M e) ≤ P (originKleinPole (M e)) :=
        actual_origin_klein_deck_le_atlas_plane t R hN (v,d) e
      have e₁ : originKleinDecoration (M e) ≤ Q (originKleinPole (M e)) :=
        actual_origin_klein_deck_le_atlas_plane t R hN (w,d) e
      rw [hMix,←hEqP,←hEqQ]
      have he := add_le_add (mul_le_mul_of_nonneg_left e₀ hα) (mul_le_mul_of_nonneg_left e₁ hβ)
      rwa [←add_mul,hβα,one_mul] at he
    have hOn (e : R.cusps.lift.group) (l m : Fin 3) (he : originKleinPole (M e) = G l)
        (hm : G l = H m) :
        originKleinSupportPlane u s (originKleinPole (M e)) = originKleinDecoration (M e) := by
      have hp : P (originKleinPole (M e)) = W (originKleinPole (M e)) := by rw [he,hValP]
      have hq : Q (originKleinPole (M e)) = W (originKleinPole (M e)) := by rw [he,hm,hValQ]
      rw [hMix,←hEqP,←hEqQ,hp,hq,←add_mul,hβα,one_mul,hDec]
    have hRec (e : R.cusps.lift.group) (l m : Fin 3) (he : originKleinPole (M e) = G l)
        (hm : G l = H m) : 1/(M e • u).im = s := by
      have hd := originKleinDecoration_pos (M e)
      have hD := (origin_horocycle_inverse_height_klein (M e) u)
      have hh := hOn e l m he hm
      change (kleinDenom u/u.im)*(1-(klein u*star (originKleinPole (M e))).re)/s = _ at hh
      rw [eq_div_iff hd.ne'] at hD
      rw [←hD] at hh
      exact mul_right_cancel₀ hd.ne' (by
        have hh' := (div_eq_iff hs.ne').mp hh
        simpa only [mul_comm s] using hh')
    have haR := hRec a j (k+1) ha hOne
    have hbR := hRec b (j+1) k hb hTwo
    constructor
    · simpa only [one_div,inv_inj] using haR.trans hbR.symm
    · intro e
      have hE := (originKleinDecoration_le_support_iff (M e) u hs).mp (hAll e)
      rw [←haR] at hE
      by_contra! hn
      exact hE.not_gt (one_div_lt_one_div_of_lt (UpperHalfPlane.im_pos _) hn)
  · rintro ⟨hTie,hMax⟩
    let s := 1/(M a • u).im
    let X := originKleinSupportPlane u s
    let r := G (j+2)
    let q' := H (k+2)
    let F := orient (G j) (G (j+1))
    have hs : 0 < s := one_div_pos.mpr (UpperHalfPlane.im_pos _)
    have hr : 0 < F r := hSeam.2.2.1
    have hq' : F q' < 0 := hSeam.2.2.2
    have hDom (e : R.cusps.lift.group) :
        originKleinDecoration (M e) ≤ X (originKleinPole (M e)) :=
      (originKleinDecoration_le_support_iff (M e) u hs).mpr
        (one_div_le_one_div_of_le (UpperHalfPlane.im_pos _) (hMax e))
    have hContact (e : R.cusps.lift.group) (he : (M e • u).im = (M a • u).im) :
        X (originKleinPole (M e)) = originKleinDecoration (M e) := by
      have hd := originKleinDecoration_pos (M e)
      have H := (eq_div_iff hd.ne').mp (origin_horocycle_inverse_height_klein (M e) u)
      change (kleinDenom u/u.im)*(1-(klein u*star (originKleinPole (M e))).re)/s = _
      rw [←H,he]
      change s*originKleinDecoration (M e)/s = _
      rw [mul_comm, mul_div_cancel_right₀ _ hs.ne']
    have hContact₀ : P (G j) = X (G j) := by
      rw [←ha,hContact a rfl,ha,hValP,←ha,hDec]
    have hContact₁ : P (G (j+1)) = X (G (j+1)) := by
      rw [←hb,hContact b hTie.symm,hb,hValP,←hb,hDec]
    obtain ⟨e₀,he₀⟩ := actual_finite_klein_decorated_corner_has_site t R v d (j+2) (.inr (by simp [hV]))
    obtain ⟨e₁,he₁⟩ := actual_finite_klein_decorated_corner_has_site t R w d (k+2) (.inr (by simp [hW]))
    change originKleinPole (M e₀) = r at he₀
    change originKleinPole (M e₁) = q' at he₁
    have hLower₀ : P r ≤ X r := by
      rw [show P r = W r from hValP (j+2),←he₀,hDec]
      exact hDom e₀
    have hLower₁ : Q q' ≤ X q' := by
      rw [show Q q' = W q' from hValQ (k+2),←he₁,hDec]
      exact hDom e₁
    have hStrict : P r < Q r :=
      actual_cubic_seam_third_plane_strict t R v w ab ef hV hW j k hSide S T hS hT d
    let A := (Q r-P r)/F r
    let C' := (X r-P r)/F r
    have hA : 0 < A := div_pos (sub_pos.mpr hStrict) hr
    have hC' : 0 ≤ C' := div_nonneg (sub_nonneg.mpr hLower₀) hr.le
    have hPQ (x : ℂ) : Q x-P x = A*F x :=
      actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d r x hr.ne'
    let X' := kleinTrianglePlane (G 0) (G 1) (G 2) (X (G 0)) (X (G 1)) (X (G 2))
    have hX' : X' = X := originKleinSupportPlane_eq_trianglePlane u s _ _ _
      (finiteOriginKleinTile_nondegenerate B)
    have hXD (x : ℂ) : X x-P x = C'*F x := by
      have h0' : P (G j) = X' (G j) := by rw [hX']; exact hContact₀
      have h1' : P (G (j+1)) = X' (G (j+1)) := by rw [hX']; exact hContact₁
      have he := kleinTrianglePlane_seam_difference (G j) (G (j+1)) r hr.ne'
        (G 0) (G 1) (G 2) (G 0) (G 1) (G 2)
        (W (G 0)) (W (G 1)) (W (G 2)) (X (G 0)) (X (G 1)) (X (G 2)) h0' h1' x
      change X' x-P x = ((X' r-P r)/F r)*F x at he
      rw [hX'] at he
      exact he
    have hA' : C' ≤ A := by
      by_contra! hbad
      have he : X q'-Q q' = (C'-A)*F q' := by
        linear_combination hXD q'-hPQ q'
      have hn : 0 ≤ X q'-Q q' := sub_nonneg.mpr hLower₁
      rw [he] at hn
      exact hn.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hbad) hq')
    let θ := C'/A
    have hθ : 0 ≤ θ := div_nonneg hC' hA.le
    have hθ' : θ ≤ 1 := (div_le_one hA).mpr hA'
    have hScale : θ*A = C' := div_mul_cancel₀ _ hA.ne'
    apply originKleinSupportPlane_combo_mem_geodesic_segment (B • z) (D • y) u h h' s
      h₀ h₁ hs (1-θ) θ (sub_nonneg.mpr hθ') hθ
    intro x
    rw [←hEqP,←hEqQ]
    change X x = (1-θ)*P x+θ*Q x
    linear_combination hXD x-θ*hPQ x-F x*hScale

end WP.V5.Brownian.BC
