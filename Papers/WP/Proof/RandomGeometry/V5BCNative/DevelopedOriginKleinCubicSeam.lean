import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTilePlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamCorners
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunayNeighborSupport

/-! On every original cubic-to-cubic seam the two true planes bend concavely. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem actual_corner_weight_pos (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) (S : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v) (d : R.cusps.lift.group) :
    0 < finiteOriginKleinWeight t R
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((d:SL(2,ℝ))*S)) (triangleKleinCorner j)) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((d:SL(2,ℝ))*S)
  let q := triangleKleinCorner j
  have hL (k : Fin 3) : 0 < L k :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v k)
  have hH : 0 < cubicOriginHeight L j := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  have hw := actual_finite_translated_origin_corner_weight t R v j hj S hS d
  change kleinActionDenom g q*(cubicOriginHeight L j*finiteOriginKleinWeight t R
    (kleinAction g q)) = 2*originKleinDecoration (triangleCornerSL j)⁻¹ at hw
  have hp : 0 < kleinActionDenom g q*(cubicOriginHeight L j*finiteOriginKleinWeight t R
    (kleinAction g q)) := by
    rw [hw]
    exact mul_pos (by norm_num) (originKleinDecoration_pos _)
  exact (mul_pos_iff_of_pos_left hH).mp
    ((mul_pos_iff_of_pos_left (kleinActionDenom_pos_closed g _ (triangleKleinCorner_norm j).le)).mp hp)

private theorem lifted_relative_corner_height {c : Code} {D : DevelopingAtlas c}
    (v w : Vertex c) (S T P : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = D.chart v) (hT : (QuotientGroup.mk T:PSL2) = D.chart w)
    (j : Fin 3) (z : ℍ) :
    (((P*S*triangleCornerSL j)⁻¹) • ((P*T) • z)).im =
      (((D.chart v*cubicOriginFrame j)⁻¹) • (D.chart w • z)).im := by
  rw [←mul_smul,show (P*S*triangleCornerSL j)⁻¹*(P*T) = (S*triangleCornerSL j)⁻¹*T by group]
  rw [←mk_smul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,QuotientGroup.mk_mul,
    hS,hT,triangleCornerSL_mk,mul_smul]

/-- The true neighboring cubic plane is strictly above the parent plane at
the parent third ideal vertex. The comparison is the original Delaunay
angle inequality, evaluated at the actual neighboring three-site center. -/
theorem actual_cubic_seam_third_plane_strict (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (S T : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v)
    (hT : (QuotientGroup.mk T:PSL2) = R.geometry.atlas.chart w) (d : R.cusps.lift.group) :
    let B := (d:SL(2,ℝ))*S
    let C := (d:SL(2,ℝ))*T
    let G := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
    let q := G (triangleKleinCorner (j+2))
    finiteOriginKleinTilePlane t R B q < finiteOriginKleinTilePlane t R C q := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro B C G q
  let H := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C)
  let W := finiteOriginKleinWeight t R
  let p := triangleKleinCorner
  let L : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) v i
  let K : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) w i
  obtain ⟨z,hzR,hzI,_,_⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV S hS d
  obtain ⟨y,hyR,hyI,hh,hSupport⟩ := actual_finite_cubic_tile_plane_eq_support t R w ef hW T hT d
  let Z := C • y
  let h := cubicOriginHeight K 2/((C*triangleCornerSL 2)⁻¹ • Z).im
  let u := G (p j)
  let ratio (i : Fin 3) := cubicOriginHeight L i/((B*triangleCornerSL i)⁻¹ • Z).im
  have hWpos (i : Fin 3) : 0 < W (G (p i)) :=
    actual_corner_weight_pos t R v i (Or.inr (by simp [hV])) S hS d
  have hTest (i : Fin 3) : originKleinSupportPlane Z h (G (p i)) = W (G (p i))*(ratio i/h) :=
    actual_finite_origin_corner_plane_value t R v i (Or.inr (by simp [hV])) S hS d Z h
  have hSame : u = H (p (k+1)) :=
    (actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T (d:SL(2,ℝ)) hS hT).1
  have hMeet : originKleinSupportPlane Z h u = W u := by
    rw [←hSupport,hSame]
    exact finiteOriginKleinTilePlane_eval t R C (k+1)
  have hExact : ratio j = h := by
    have he : W u*(ratio j/h) = W u*1 := by rw [mul_one,←hTest j,hMeet]
    exact (div_eq_iff hh.ne').mp (mul_left_cancel₀ (hWpos j).ne' he) |>.trans (one_mul h)
  have hLocal := actual_adjacent_cubic_origin_third_site_higher t R v w ab ef hV hW j k
    hSide z y ⟨hzR,hzI⟩ ⟨hyR,hyI⟩
  have hRatio (i : Fin 3) : ratio i = cubicOriginHeight L i /
      (((R.geometry.atlas.chart v*cubicOriginFrame i)⁻¹) • (R.geometry.atlas.chart w • y)).im := by
    dsimp only [ratio,Z,B,C]
    rw [lifted_relative_corner_height v w S T (d:SL(2,ℝ)) hS hT i y]
  have hBetter : h < ratio (j+2) := by
    rw [←hExact,hRatio,hRatio]
    exact hLocal
  have hCoeff : 1 < ratio (j+2)/h := by
    apply (lt_div_iff₀ hh).mpr
    simpa only [one_mul] using hBetter
  rw [finiteOriginKleinTilePlane_eval t R B (j+2),hSupport,hTest (j+2)]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hCoeff (hWpos (j+2))

end WP.V5.Brownian.BC
