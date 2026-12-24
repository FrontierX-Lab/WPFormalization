import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTilePlane

/-! On a genuine folded leaf, the undecorated third cusp lies on the original folded plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot OpeningHead
open WP.V5.Local WP.V5.Local.Representation

private theorem folded_weight_interpolant (s : ℝ) (q : ℂ) :
    kleinTrianglePlane (-Complex.I) 1 Complex.I (2*s) s 0 q = s*(1-q.im) := by
  norm_num [kleinTrianglePlane,orient,cross]
  ring

theorem triangleCornerSL_inv_decoration (j : Fin 3) :
    originKleinDecoration (triangleCornerSL j)⁻¹ = if j = 1 then 1 else 2 := by
  fin_cases j <;>
    norm_num [originKleinDecoration,triangleCornerSL,triangleCycleMatrix,pow_two,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

/-- The ideal null-cusp plane of an actual folded triangle, including all of
its lifts. In the original normalized leaf coordinates this is the horocycle
diameter times the complementary imaginary Klein coordinate. -/
theorem actual_finite_folded_tile_plane (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (j : Fin (t.val.1.numLeaves+1))
    (S : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels j).val)
    (d : R.cusps.lift.group) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let v := (R.leafLabels j).val
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let s := (horocycleData L).1
    let B := (d:SL(2,ℝ))*S
    let g := Matrix.SpecialLinearGroup.mapGL ℝ B
    kleinActionDenom g q * finiteOriginKleinTilePlane t R B (kleinAction g q) =
      2*(s*(1-q.im)) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro v L s B g
  let W := finiteOriginKleinWeight t R
  let p := triangleKleinCorner
  let G := kleinAction g
  let D := kleinActionDenom g
  have hv : vertexAngles (.inl t.val) v = none := (R.leafLabels j).property
  have hL (i : Fin 3) : 0 < L i := mul_pos
    (OriginLevelDictionary.actual_finiteOriginScale_positive t)
    (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v i)
  have hConst (i : Fin 3) : L i = L 0 := by simp [L,vertexLambdas,hv]
  have hs : 0 < s := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    dsimp only [s,horocycleData]
    positivity
  have he (i : Fin 3) (hi : i ≠ 2) : cubicOriginHeight L i = s⁻¹ := by
    fin_cases i
    · rfl
    · change cubicOriginHeight L 1 = s⁻¹
      have h10 : (1:Fin 3) ≠ 0 := by decide
      simp [cubicOriginHeight,s,horocycleData,h10,hConst]
    · exact (hi rfl).elim
  have hbase (i : Fin 3) (hi : i ≠ 2) :
      W (G (p i)) = 2*((if i = 1 then 1 else 2)*s)/D (p i) := by
    have hw := actual_finite_translated_origin_corner_weight t R v i (Or.inl hi) S hS d
    change D (p i)*(cubicOriginHeight L i*W (G (p i))) =
      2*originKleinDecoration (triangleCornerSL i)⁻¹ at hw
    rw [he i hi,triangleCornerSL_inv_decoration] at hw
    have hD : D (p i) ≠ 0 := (kleinActionDenom_pos_closed g _ (triangleKleinCorner_norm i).le).ne'
    apply (eq_div_iff hD).mpr
    field_simp [hs.ne'] at hw
    linear_combination hw
  have h0 := hbase 0 (by decide)
  have h1 := hbase 1 (by decide)
  norm_num at h0 h1
  change W (G (p 0)) = 2*(2*s)/D (p 0) at h0
  change W (G (p 1)) = 2*s/D (p 1) at h1
  have h2 : W (G (p 2)) = 2*0/D (p 2) := by
    norm_num [p,triangleKleinCorner]
    exact actual_finite_translated_folded_corner_weight_zero t R j S hS d
  have hOcc : orient (p 0) (p 1) (p 2) ≠ 0 := by norm_num [p,triangleKleinCorner,orient,cross]
  change D q * kleinTrianglePlane (G (p 0)) (G (p 1)) (G (p 2))
    (W (G (p 0))) (W (G (p 1))) (W (G (p 2))) (G q) = _
  rw [h0,h1,h2,kleinTrianglePlane_transport _ _ _ _ _
    (triangleKleinCorner_norm 0).le (triangleKleinCorner_norm 1).le
    (triangleKleinCorner_norm 2).le hq hOcc]
  congr 1
  exact folded_weight_interpolant s q

/-- A folded tile's true plane can be read directly from the ordinary
height in its actual labelled cusp chart. -/
theorem actual_finite_folded_tile_plane_from_height (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (j : Fin (t.val.1.numLeaves+1))
    (S : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels j).val)
    (d : R.cusps.lift.group) (z : ℍ) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let v := (R.leafLabels j).val
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let B := (d:SL(2,ℝ))*S
    finiteOriginKleinTilePlane t R B (klein z) =
      2*(horocycleData L).1*z.im/(kleinDenom z*(B⁻¹ • z).im) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro v L B
  let s := (horocycleData L).1
  let g := Matrix.SpecialLinearGroup.mapGL ℝ B
  let w := B⁻¹ • z
  have hz : g • w = z := by
    change B • (B⁻¹ • z) = z
    exact smul_inv_smul B z
  have hk : kleinAction g (klein w) = klein z := by rw [kleinAction_klein,hz]
  have hq : ‖klein w‖ ≤ 1 := (klein_norm_lt_one w).le
  have hTransform := actual_finite_folded_tile_plane t R j S hS d (klein w) hq
  change kleinActionDenom g (klein w) *
    finiteOriginKleinTilePlane t R B (kleinAction g (klein w)) = 2*(s*(1-(klein w).im))
    at hTransform
  have hC : 1-(klein w).im = 2/kleinDenom w := by
    change 1-(w.re^2+w.im^2-1)/kleinDenom w = _
    field_simp [(kleinDenom_pos w).ne']
    dsimp only [kleinDenom]
    ring
  have hE := (mobiusEnergy_pos g w).ne'
  have hW := (kleinDenom_pos w).ne'
  rw [hk,kleinActionDenom_klein,hC] at hTransform
  have he : finiteOriginKleinTilePlane t R B (klein z) = 2*s/mobiusEnergy g w := by
    field_simp [hE]
    field_simp [hW] at hTransform
    linarith only [hTransform]
  have hD := UpperHalfPlane.normSq_denom_pos g w.im_ne_zero
  have hzD := kleinDenom_smul g w
  have hzI := UpperHalfPlane.im_smul_eq_div_normSq g w
  have hDet : g.det.val = 1 := B.det_coe
  rw [hz,hDet,abs_one,one_mul] at hzI
  rw [hz] at hzD
  rw [he]
  change 2*s/mobiusEnergy g w = 2*s*z.im/(kleinDenom z*w.im)
  rw [hzD,hzI]
  field_simp [hD.ne',hE,w.im_pos.ne']


end WP.V5.Brownian.BC
