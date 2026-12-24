import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestCubic
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOldDelaunayRoot

/-! The original folded root's complete outward ray has its true nearest pair.
The supporting plane interpolates between the adjacent cubic and folded planes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.OpeningHead

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem origin_support_plane_real_formula (z : ℍ) (h : ℝ) (q : ℂ) :
    originKleinSupportPlane z h q =
      (z.re^2+z.im^2+1-(2*z.re*q.re+(z.re^2+z.im^2-1)*q.im))/(z.im*h) := by
  simp only [originKleinSupportPlane,Complex.star_def,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,klein]
  have hD := (kleinDenom_pos z).ne'
  simp only [div_eq_mul_inv,mul_neg,sub_neg_eq_add]
  have he : kleinDenom z*(kleinDenom z)⁻¹ = 1 := mul_inv_cancel₀ hD
  dsimp only [kleinDenom] at he ⊢
  linear_combination
    -(((z.re^2+z.im^2-1)*q.im+2*z.re*q.re)*z.im⁻¹*h⁻¹)*he

private theorem origin_root_support_formula (D : ℝ) (hD : 0 < D) (z : ℍ) (q : ℂ) :
    let u := z.re^2+z.im^2
    originKleinSupportPlane z (u/(D*z.im)) q =
      D*(1-q.im)+(D/u)*(1+q.im-2*z.re*q.re) := by
  intro u
  have hu : 0 < u := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
  rw [origin_support_plane_real_formula]
  change (u+1-(2*z.re*q.re+(u-1)*q.im))/(z.im*(u/(D*z.im))) = _
  field_simp [hD.ne',hu.ne',z.im_pos.ne']
  ring

private theorem actual_root_plane_and_corners (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let r := rootVertex (.inl t.val)
    let a := (r,(1:R.cusps.lift.group))
    let D := Real.sqrt 2/finiteOriginScale t.val
    (∀ j : Fin 3, finiteOriginKleinTileCorner t R a j = triangleKleinCorner j) ∧
      ∀ q : ℂ, ‖q‖ ≤ 1 → finiteOriginKleinAtlasPlane t R a q = D*(1-q.im) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro r a D
  let S := finiteOriginKleinChart t R r
  let l := R.leafLabels.symm ⟨r,by rfl⟩
  have hLabel : (R.leafLabels l).val = r :=
    congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨r,by rfl⟩)
  have hM : (QuotientGroup.mk S:PSL2) = 1 := by
    rw [show (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart r from
      finiteOriginKleinChart_mk t R r,R.geometry.atlas.root_chart]
  have hMk : (QuotientGroup.mk S:PSL2) = QuotientGroup.mk (1:SL(2,ℝ)) := by
    rw [hM,QuotientGroup.mk_one]
  have hS₁ : (QuotientGroup.mk (1:SL(2,ℝ)):PSL2) = R.geometry.atlas.chart (R.leafLabels l).val := by
    rw [hLabel,R.geometry.atlas.root_chart,QuotientGroup.mk_one]
  have hBall (q : ℂ) (h : ‖q‖ ≤ 1) : q ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using h
  have hG (j : Fin 3) : finiteOriginKleinTileCorner t R a j = triangleKleinCorner j := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((1:R.cusps.lift.group):SL(2,ℝ))*S))
      (triangleKleinCorner j) = _
    rw [Subgroup.coe_one,one_mul,slKleinAction_eq_of_mk_eq_closed S 1
        hMk (hBall _ (triangleKleinCorner_norm j).le),
      map_one,kleinAction_one_closed (hBall _ (triangleKleinCorner_norm j).le)]
  refine ⟨hG,fun q hq => ?_⟩
  have hPlane : finiteOriginKleinAtlasPlane t R a = finiteOriginKleinTilePlane t R (1:SL(2,ℝ)) := by
    let W := finiteOriginKleinWeight t R
    let G := finiteOriginKleinTileCorner t R a
    let p := triangleKleinCorner
    have ha (j : Fin 3) : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (1:SL(2,ℝ)))
        (p j) = p j := by rw [map_one,kleinAction_one_closed (hBall _ (triangleKleinCorner_norm j).le)]
    change kleinTrianglePlane (G 0) (G 1) (G 2) (W (G 0)) (W (G 1)) (W (G 2)) = _
    have hG' (j : Fin 3) : G j = p j := hG j
    rw [hG',hG',hG']
    unfold finiteOriginKleinTilePlane
    dsimp only [p] at ha
    simp only [ha]
    rfl
  have hTransform := actual_finite_folded_tile_plane t R l (1:SL(2,ℝ)) hS₁
    (1:R.cusps.lift.group) q hq
  let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) (R.leafLabels l).val k
  let A := ((1:R.cusps.lift.group):SL(2,ℝ))*(1:SL(2,ℝ))
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  change kleinActionDenom g q * finiteOriginKleinTilePlane t R A (kleinAction g q) =
    2*((horocycleData L).1*(1-q.im)) at hTransform
  have hA : A = 1 := by simp [A]
  have hL (k : Fin 3) : L k = finiteOriginScale t.val := by
    simp [L,hLabel,r,rootVertex,vertexLambdas,vertexAngles,incomingLambda,incomingLabel]
  have hD : (horocycleData L).1 = D := by
    simp only [horocycleData,hL,D]
    have hs := (OriginLevelDictionary.actual_finiteOriginScale_positive t).ne'
    field_simp [hs]
  have hDenom : kleinActionDenom (1:GL (Fin 2) ℝ) q = 2 := by
    norm_num [kleinActionDenom]
  dsimp only [g] at hTransform
  rw [hA,map_one,kleinAction_one_closed (hBall q hq),hDenom,hD] at hTransform
  rw [hPlane]
  linarith only [hTransform]

/-- The former classical root-corner input follows from the original
finite atlas and its globally supporting concave roof. -/
theorem actual_old_opening_root_delaunay : ClassicalBCOldRootDelaunay := by
  intro t R hN
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Δ := R.cusps.lift.group
  let r := rootVertex (.inl t.val)
  let v := oldOpeningAdjacentVertex t.val
  let a := (r,(1:Δ))
  let b := (v,(1:Δ))
  let D := Real.sqrt 2/finiteOriginScale t.val
  let ab := openingHeadAngles t.val
  let L : LambdaTriple := fun j => finiteOriginScale t.val * vertexLambdas (.inl t.val) v j
  let P := finiteOriginKleinAtlasPlane t R a
  let Q := finiteOriginKleinAtlasPlane t R b
  let S := finiteOriginKleinChart t R r
  let T := finiteOriginKleinChart t R v
  have hS := finiteOriginKleinChart_mk t R r
  have hT := finiteOriginKleinChart_mk t R v
  have hV : vertexAngles (.inl t.val) v = some ab := old_opening_adjacent_vertex_angles t.val hN
  have hSide : AdjacentSides (.inl t.val) r 0 v 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hD : 0 < D := div_pos (by positivity) (OriginLevelDictionary.actual_finiteOriginScale_positive t)
  obtain ⟨hRoot,hLeaf⟩ := actual_root_plane_and_corners t R
  have hLeafP (q : ℂ) (hq : ‖q‖ ≤ 1) : P q = D*(1-q.im) := hLeaf q hq
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas r v 0 0 hSide
    S T (1:SL(2,ℝ)) hS hT
  let B := ((1:Δ):SL(2,ℝ))*T
  obtain ⟨z,_,_,hh,hPlane⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV T hT (1:Δ)
  let Z := B • z
  let u := Z.re^2+Z.im^2
  let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
  have hPos : 0 < h := hh
  have hQ : Q = originKleinSupportPlane Z h := hPlane
  have hMap (j : Fin 3) : finiteOriginKleinTileCorner t R a j =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((1:SL(2,ℝ))*S)) (triangleKleinCorner j) := by
    simp [finiteOriginKleinTileCorner,a,S]
  have hMap' (j : Fin 3) : finiteOriginKleinTileCorner t R b j =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((1:SL(2,ℝ))*T)) (triangleKleinCorner j) := by
    simp [finiteOriginKleinTileCorner,b,T]
  have hSame₀ : finiteOriginKleinTileCorner t R a 0 = finiteOriginKleinTileCorner t R b 1 := by
    rw [hMap,hMap']
    exact hSeam.1
  have hSame₁ : finiteOriginKleinTileCorner t R a 1 = finiteOriginKleinTileCorner t R b 0 := by
    rw [hMap,hMap']
    exact hSeam.2.1
  have hWeight₀ : Q (-Complex.I) = 2*D := by
    have hw₀ : Q (finiteOriginKleinTileCorner t R b 1) =
        finiteOriginKleinWeight t R (finiteOriginKleinTileCorner t R b 1) :=
      finiteOriginKleinTilePlane_eval t R _ 1
    have hw₁ : P (finiteOriginKleinTileCorner t R a 0) =
        finiteOriginKleinWeight t R (finiteOriginKleinTileCorner t R a 0) :=
      finiteOriginKleinTilePlane_eval t R _ 0
    rw [←hSame₀,hRoot] at hw₀
    rw [hRoot] at hw₁
    change Q (-Complex.I) = finiteOriginKleinWeight t R (-Complex.I) at hw₀
    change P (-Complex.I) = finiteOriginKleinWeight t R (-Complex.I) at hw₁
    rw [hw₀,←hw₁,hLeafP _ (by simp),Complex.neg_im,Complex.I_im]
    ring
  have hWeight₁ : Q 1 = D := by
    have hw₀ : Q (finiteOriginKleinTileCorner t R b 0) =
        finiteOriginKleinWeight t R (finiteOriginKleinTileCorner t R b 0) :=
      finiteOriginKleinTilePlane_eval t R _ 0
    have hw₁ : P (finiteOriginKleinTileCorner t R a 1) =
        finiteOriginKleinWeight t R (finiteOriginKleinTileCorner t R a 1) :=
      finiteOriginKleinTilePlane_eval t R _ 1
    rw [←hSame₁,hRoot] at hw₀
    rw [hRoot] at hw₁
    change Q 1 = finiteOriginKleinWeight t R 1 at hw₀
    change P 1 = finiteOriginKleinWeight t R 1 at hw₁
    rw [hw₀,←hw₁,hLeafP _ (by simp),Complex.one_im,sub_zero,mul_one]
  have hA : h = u/(D*Z.im) := by
    rw [hQ,origin_support_plane_real_formula] at hWeight₀
    rw [Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im] at hWeight₀
    field_simp [hPos.ne',Z.im_pos.ne'] at hWeight₀
    field_simp [hD.ne',Z.im_pos.ne']
    dsimp only [u]
    linarith only [hWeight₀]
  have hB : h = ((Z.re-1)^2+Z.im^2)/(D*Z.im) := by
    rw [hQ,origin_support_plane_real_formula,Complex.one_re,Complex.one_im] at hWeight₁
    field_simp [hPos.ne',Z.im_pos.ne'] at hWeight₁
    field_simp [hD.ne',Z.im_pos.ne']
    nlinarith only [hWeight₁]
  have hC : h = (horocycleData L).2.2 / (((R.geometry.atlas.chart v)⁻¹) • Z).im := by
    change cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im = _
    have hCorner : triangleCornerSL 2 = 1 := by simp [triangleCornerSL]
    have hMk : (QuotientGroup.mk B:PSL2) = R.geometry.atlas.chart v := by
      change (QuotientGroup.mk (((1:Δ):SL(2,ℝ))*T):PSL2) = _
      rw [Subgroup.coe_one,one_mul,hT]
    rw [hCorner,mul_one,←mk_smul,QuotientGroup.mk_inv,hMk]
    norm_num [cubicOriginHeight]
  refine ⟨Z,?_⟩
  change u/(D*Z.im) = ((Z.re-1)^2+Z.im^2)/(D*Z.im) ∧
    u/(D*Z.im) = _ ∧ _
  refine ⟨hA.symm.trans hB,hA.symm.trans hC,?_⟩
  intro W hWX hWY γ
  let m := W.re^2+W.im^2
  let s := u/m
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let d := R.cusps.lift.equivalence.symm γ
  let M := C⁻¹*((d⁻¹:Δ):SL(2,ℝ))
  let q := originKleinPole M
  have hq : ‖q‖ ≤ 1 := (originKleinPole_norm M).le
  have hu : 0 < u := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos Z.im_pos)
  have hm : 0 < m := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos W.im_pos)
  have hum : u ≤ m := by
    have he := (sq_le_sq₀ Z.im_pos.le W.im_pos.le).mpr hWY
    dsimp only [u,m]
    rw [hWX]
    linarith only [he]
  have hs : 0 ≤ s := div_nonneg hu.le hm.le
  have hs₁ : s ≤ 1 := (div_le_one hm).mpr hum
  have hLine : originKleinSupportPlane W (m/(D*W.im)) q = (1-s)*(P q)+s*(Q q) := by
    have hW : originKleinSupportPlane W (m/(D*W.im)) q =
        D*(1-q.im)+(D/m)*(1+q.im-2*W.re*q.re) := origin_root_support_formula D hD W q
    have hZ : originKleinSupportPlane Z (u/(D*Z.im)) q =
        D*(1-q.im)+(D/u)*(1+q.im-2*Z.re*q.re) := origin_root_support_formula D hD Z q
    rw [hLeafP q hq,hQ,hA,hW,hZ,hWX]
    dsimp only [s]
    field_simp [hu.ne',hm.ne']
    ring
  have hp : originKleinDecoration M ≤ P q := actual_origin_klein_deck_le_atlas_plane t R hN a d
  have hq' : originKleinDecoration M ≤ Q q := actual_origin_klein_deck_le_atlas_plane t R hN b d
  have hMix : originKleinDecoration M ≤ originKleinSupportPlane W (m/(D*W.im)) q := by
    rw [hLine]
    have he := add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs₁))
      (mul_le_mul_of_nonneg_left hq' hs)
    linarith only [he]
  have hhW : 0 < m/(D*W.im) := div_pos hm (mul_pos hD W.im_pos)
  have hRes := (originKleinDecoration_le_support_iff M W hhW).mp hMix
  have hLift : (QuotientGroup.mk (d:SL(2,ℝ)):PSL2) = (γ:PSL2) := by
    rw [R.cusps.lift.projects,R.cusps.lift.equivalence.apply_symm_apply]
  have hMk : (QuotientGroup.mk M:PSL2) = (QuotientGroup.mk C:PSL2)⁻¹*(γ:PSL2)⁻¹ := by
    change (QuotientGroup.mk (C⁻¹*(d:SL(2,ℝ))⁻¹):PSL2) = _
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,QuotientGroup.mk_inv,hLift]
  rw [←mk_smul,hMk] at hRes
  exact hRes

/-- The actual old root Voronoï branch is exactly its full finite outward ray.
Its ideal endpoint is not adjoined as a point of the upper half-plane. -/
theorem actual_old_opening_root_voronoi_stem_eq_ray (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) :
    ∃ v ∈ oldOpeningRootVoronoiCorner t R,
      oldOpeningRootVoronoiStem t R = {z : ℍ | z.re = v.re ∧ v.im ≤ z.im} := by
  obtain ⟨v,hv⟩ := actual_old_opening_root_delaunay t R hN
  exact ⟨v,hv,old_opening_root_voronoi_stem_eq_ray t R hN hv⟩

end WP.V5.Brownian.BC.OpeningHead
