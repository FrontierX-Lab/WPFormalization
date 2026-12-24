import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasWeights
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAffine
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginTrivalentPoint

/-! The cubic and folded pieces of the original decorated affine surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot OpeningHead
open WP.V5.Local WP.V5.Local.Representation

/-- The affine plane made from the common physical weights on the three exact
ideal vertices of an original tile in its specified SL frame. -/
def finiteOriginKleinTilePlane (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (B : SL(2,ℝ)) : ℂ → ℝ :=
  let G (j : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
  let W := finiteOriginKleinWeight t R
  kleinTrianglePlane (G 0) (G 1) (G 2) (W (G 0)) (W (G 1)) (W (G 2))

theorem finiteOriginKleinTile_nondegenerate (B : SL(2,ℝ)) :
    let G (j : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
    orient (G 0) (G 1) (G 2) ≠ 0 := by
  intro G
  have hBall (j : Fin 3) := (triangleKleinCorner_norm j).le
  have he := (kleinAction_orient_sign_closed (Matrix.SpecialLinearGroup.mapGL ℝ B)
    _ _ _ (hBall 0) (hBall 1) (hBall 2)).1
  apply ne_of_gt (he.mpr ?_)
  have hDet : ((Matrix.SpecialLinearGroup.mapGL ℝ B).val).det = 1 := B.det_coe
  rw [hDet]
  norm_num [triangleKleinCorner,orient,cross]

theorem finiteOriginKleinTilePlane_eval (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (B : SL(2,ℝ)) (j : Fin 3) :
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
    finiteOriginKleinTilePlane t R B q = finiteOriginKleinWeight t R q := by
  intro q
  let G (j : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
  have he := kleinTrianglePlane_eval (G 0) (G 1) (G 2) (finiteOriginKleinWeight t R (G 0))
    (finiteOriginKleinWeight t R (G 1)) (finiteOriginKleinWeight t R (G 2))
    (finiteOriginKleinTile_nondegenerate B)
  fin_cases j
  · exact he.1
  · exact he.2.1
  · exact he.2.2

/-- At a genuine decorated corner of a lifted tile, the support plane tests
the exact physical inverse height of its original horocycle. -/
theorem actual_finite_origin_corner_plane_value (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) (S : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v) (d : R.cusps.lift.group)
    (z : ℍ) (h : ℝ) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let B := (d:SL(2,ℝ))*S
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
    originKleinSupportPlane z h q = finiteOriginKleinWeight t R q *
      ((cubicOriginHeight L j/((B*triangleCornerSL j)⁻¹ • z).im)/h) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro L B q
  let g := Matrix.SpecialLinearGroup.mapGL ℝ B
  let p := triangleKleinCorner j
  let M := (B*triangleCornerSL j)⁻¹
  have hq : originKleinPole M = q := by
    change originKleinPole (B*triangleCornerSL j)⁻¹ =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
    rw [originKleinPole_eq_actual_ideal_point,inv_inv,←triangleCornerSL_klein_I]
    have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by
      norm_num [Metric.mem_closedBall,dist_eq_norm]
    exact slKleinAction_mul_closed _ _ hI
  have hp : originKleinPole (triangleCornerSL j)⁻¹ = p := by
    rw [originKleinPole_eq_actual_ideal_point,inv_inv,triangleCornerSL_klein_I]
  have hw := actual_finite_translated_origin_corner_weight t R v j hj S hS d
  have hd := originKleinDecoration_precompose B (triangleCornerSL j)⁻¹
  rw [hp,←mul_inv_rev] at hd
  change kleinActionDenom g p * originKleinDecoration M = _ at hd
  have hh : cubicOriginHeight L j * finiteOriginKleinWeight t R q = originKleinDecoration M :=
    mul_left_cancel₀ (kleinActionDenom_pos_closed g p (triangleKleinCorner_norm j).le).ne'
      (hw.trans hd.symm)
  have hInverse := origin_horocycle_inverse_height_klein M z
  rw [hq] at hInverse
  have he := (eq_div_iff (originKleinDecoration_pos M).ne').mp hInverse
  change (kleinDenom z/z.im)*(1-(klein z*star q).re)/h = _
  rw [←he,←hh]
  change 1/(M • z).im * (cubicOriginHeight L j * finiteOriginKleinWeight t R q)/h =
    finiteOriginKleinWeight t R q * (cubicOriginHeight L j/(M • z).im/h)
  simp only [div_eq_mul_inv]
  ring

/-- The genuine three-site point gives the actual cubic's affine tile plane.
The point may lie beyond one side of an obtuse cubic tile. -/
theorem actual_finite_cubic_tile_plane_eq_support (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (S : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v) (d : R.cusps.lift.group) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let B := (d:SL(2,ℝ))*S
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    ∃ y : ℍ, y.re = p*Real.cos ab.2 ∧ y.im = p*Real.sin ab.2 ∧
      let Z := B • y
      let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
      0 < h ∧ finiteOriginKleinTilePlane t R B = originKleinSupportPlane Z h := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro B L p
  obtain ⟨a,y,hyR,hyI,hSite,hEqual⟩ := actual_cubic_origin_equivalent_three_levels t R v ab hV
  let Z := B • y
  let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
  have hLift (j : Fin 3) : ((B*triangleCornerSL j)⁻¹ • Z).im =
      (((R.geometry.atlas.chart v*cubicOriginFrame j)⁻¹) •
        (R.geometry.atlas.chart v • y)).im := by
    have he : ((B*triangleCornerSL j)⁻¹ • (B • y)) =
        (triangleCornerSL j)⁻¹ • y := by rw [mul_inv_rev,mul_smul,inv_smul_smul]
    rw [he,←mk_smul,QuotientGroup.mk_inv,triangleCornerSL_mk]
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hOne (j : Fin 3) : cubicOriginHeight L j/((B*triangleCornerSL j)⁻¹ • Z).im = h := by
    show _ = cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
    rw [hLift,hLift,hSite,hSite,(hEqual _).mpr rfl j]
  have hL (j : Fin 3) : 0 < L j :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v j)
  have hPos : 0 < h := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    change 0 < cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
    apply div_pos _ (UpperHalfPlane.im_pos _)
    norm_num [cubicOriginHeight,horocycleData]
    positivity
  let G (j : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)
  have hValue (j : Fin 3) : originKleinSupportPlane Z h (G j) = finiteOriginKleinWeight t R (G j) := by
    have he := actual_finite_origin_corner_plane_value t R v j (Or.inr (by simp [hV])) S hS d Z h
    change _ = _ * ((cubicOriginHeight L j/((B*triangleCornerSL j)⁻¹ • Z).im)/h) at he
    rw [hOne,div_self hPos.ne',mul_one] at he
    exact he
  refine ⟨y,hyR,hyI,hPos,?_⟩
  change kleinTrianglePlane (G 0) (G 1) (G 2)
    (finiteOriginKleinWeight t R (G 0)) (finiteOriginKleinWeight t R (G 1))
    (finiteOriginKleinWeight t R (G 2)) = _
  rw [←hValue 0,←hValue 1,←hValue 2]
  exact originKleinSupportPlane_eq_trianglePlane _ _ _ _ _ (finiteOriginKleinTile_nondegenerate B)

end WP.V5.Brownian.BC
