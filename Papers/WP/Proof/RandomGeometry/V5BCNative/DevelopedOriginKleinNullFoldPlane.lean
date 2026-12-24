import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoof

/-! The actual folded plane has its original ideal cusp as a null endpoint
of the same Klein support coordinates used at cubic centers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The affine support plane with its specified Klein center and scale.
The center may be finite or on the original ideal circle. -/
def kleinPhysicalSupport (p : ℂ) (c : ℝ) (q : ℂ) : ℝ :=
  c*(1-(p*star q).re)

theorem originKleinSupportPlane_eq_physical (z : ℍ) (h : ℝ) :
    originKleinSupportPlane z h = kleinPhysicalSupport (klein z) ((kleinDenom z/z.im)/h) := by
  funext q
  simp only [originKleinSupportPlane,kleinPhysicalSupport,div_eq_mul_inv]
  ring

/-- The affine plane of an actual folded leaf has its original labelled
cusp as the ideal Klein center, with the true horocycle-size factor. -/
theorem actual_finite_folded_tile_plane_eq_ideal_support (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (i : Fin (t.val.1.numLeaves+1))
    (d : R.cusps.lift.group) :
    let a := ((R.leafLabels i).val,d)
    let p := finiteOriginKleinTileCorner t R a 2
    ∃ c > 0, finiteOriginKleinAtlasPlane t R a = kleinPhysicalSupport p c := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro a p
  let v := (R.leafLabels i).val
  let S := finiteOriginKleinChart t R v
  let B := (d:SL(2,ℝ))*S
  let L : LambdaTriple := fun k => finiteOriginScale t.val*vertexLambdas (.inl t.val) v k
  let s := (horocycleData L).1
  let c := 2*s/originKleinDecoration B⁻¹
  let P := finiteOriginKleinAtlasPlane t R a
  let X := kleinPhysicalSupport p c
  have hS := finiteOriginKleinChart_mk t R v
  have hL (k : Fin 3) : 0 < L k :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v k)
  have hs : 0 < s := by
    have h₀ := hL 0
    have h₁ := hL 1
    have h₂ := hL 2
    dsimp only [s,horocycleData]
    positivity
  refine ⟨c,div_pos (mul_pos (by norm_num) hs) (originKleinDecoration_pos _),?_⟩
  have hp : originKleinPole B⁻¹ = p := by
    rw [originKleinPole_eq_actual_ideal_point,inv_inv]
    rfl
  have hFinite (y : ℍ) : P (klein y) = X (klein y) := by
    have h := actual_finite_folded_tile_plane_from_height t R i S hS d y
    change P (klein y) = 2*s*y.im/(kleinDenom y*(B⁻¹ • y).im) at h
    rw [h]
    have he := origin_horocycle_inverse_height_klein B⁻¹ y
    rw [hp] at he
    have hSwap : (klein y*star p).re = (p*star (klein y)).re := by
      simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    change 2*s*y.im/(kleinDenom y*(B⁻¹ • y).im) = c*(1-(p*star (klein y)).re)
    rw [←hSwap]
    calc
      _ = (2*s*y.im/kleinDenom y)*(1/(B⁻¹ • y).im) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ = c*(1-(klein y*star p).re) := by
        rw [he]
        dsimp only [c]
        field_simp [(kleinDenom_pos y).ne',y.im_pos.ne',(originKleinDecoration_pos B⁻¹).ne']
  have hBall : EqOn P X (ball (0:ℂ) 1) := by
    intro q hq
    let y := kleinHomeomorph.symm ⟨q,hq⟩
    have hy : klein y = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,hq⟩)
    rw [←hy]
    exact hFinite y
  have hCont : Continuous X := by
    unfold X kleinPhysicalSupport
    fun_prop
  have hClosed : EqOn P X (closedBall (0:ℂ) 1) := by
    apply hBall.of_subset_closure (finiteOriginKleinAtlasPlane_continuous t R a).continuousOn
      hCont.continuousOn ball_subset_closedBall
    rw [closure_ball 0 (by norm_num : (1:ℝ) ≠ 0)]
  let G := finiteOriginKleinTileCorner t R a
  let W := finiteOriginKleinWeight t R
  have hRepr : kleinTrianglePlane 0 1 Complex.I (P 0) (P 1) (P Complex.I) = P :=
    kleinTrianglePlane_reconstruct 0 1 Complex.I (G 0) (G 1) (G 2)
      (W (G 0)) (W (G 1)) (W (G 2)) (by norm_num [orient,cross])
  have h₀ : P 0 = X 0 :=
    hClosed (by norm_num [mem_closedBall,dist_zero_right] : 0 ∈ closedBall (0:ℂ) 1)
  have h₁ : P 1 = X 1 :=
    hClosed (by norm_num [mem_closedBall,dist_zero_right] : 1 ∈ closedBall (0:ℂ) 1)
  have hI : P Complex.I = X Complex.I :=
    hClosed (by norm_num [mem_closedBall,dist_zero_right] : Complex.I ∈ closedBall (0:ℂ) 1)
  change P = X
  funext q
  have he := congrFun hRepr q
  rw [h₀,h₁,hI] at he
  rw [←he]
  simp [kleinTrianglePlane,orient,cross,X,kleinPhysicalSupport,
    Complex.sub_re,Complex.sub_im,Complex.mul_re]
  ring

end WP.V5.Brownian.BC
