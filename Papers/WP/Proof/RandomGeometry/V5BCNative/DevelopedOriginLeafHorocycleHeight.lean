import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldPlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoofSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedEdge

/-! The exact maximal height of an original ordinary leaf horocycle over
all translates of the original origin cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem originPole_complement (M : SL(2,ℝ)) :
    1-(originKleinPole M).im = (M 1 0)^2 * originKleinDecoration M := by
  have hDen : (M 1 0)^2+(M 1 1)^2 ≠ 0 := by
    intro h
    have hPos := originKleinDecoration_pos M
    change 0 < 2 / ((M 1 0)^2+(M 1 1)^2) at hPos
    simp [h] at hPos
  change 1-((M 1 1)^2-(M 1 0)^2)/((M 1 0)^2+(M 1 1)^2) =
    (M 1 0)^2 * (2/((M 1 0)^2+(M 1 1)^2))
  field_simp [hDen]
  ring

theorem folded_mobius_height (M : SL(2,ℝ)) (z : ℍ) :
    (M • z).im = z.im/((M 1 0*z.re+M 1 1)^2+(M 1 0*z.im)^2) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  change (g • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |M.val.det| * z.im / Complex.normSq ((M 1 0 : ℂ)*(z:ℂ)+M 1 1) = _
  simp [M.property,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]

/-- The denominator of every real root lift over the folded chart is
bounded below by the same reciprocal leaf size. A genuine origin site
at the folded tile attains the bound in the lower-left coefficient. -/
theorem actual_finite_leaf_horocycle_origin_height (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (j : Fin (t.val.1.numLeaves+1)) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Δ := R.cusps.lift.group
    let v := (R.leafLabels j).val
    let S := finiteOriginKleinChart t R v
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1, by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let s := Real.sqrt 2 / (finiteOriginScale t.val * incomingLambda (.inl t.val) v)
    (∀ a : Δ, ∀ z : ℍ, z.im = 1 → ((A⁻¹*((a⁻¹ : Δ):SL(2,ℝ))*S) • z).im ≤ s) ∧
      ∃ (a : Δ) (z : ℍ), z.im = 1 ∧ ((A⁻¹*((a⁻¹ : Δ):SL(2,ℝ))*S) • z).im = s := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Δ v S i A s
  let B := finiteOriginKleinAtlasPlane t R (v,1)
  have hB : B = finiteOriginKleinTilePlane t R S := by
    simp only [B,finiteOriginKleinAtlasPlane,Subgroup.coe_one,one_mul,S]
  let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
  have hv : vertexAngles (.inl t.val) v = none := (R.leafLabels j).property
  have hL (k : Fin 3) : L k = finiteOriginScale t.val * incomingLambda (.inl t.val) v := by
    simp [L,vertexLambdas,hv]
  have hD : 0 < finiteOriginScale t.val * incomingLambda (.inl t.val) v := by
    exact mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t) (Real.exp_pos _)
  have hs : 0 < s := div_pos (Real.sqrt_pos.mpr (by norm_num)) hD
  have hFoldSize : (horocycleData L).1 = s := by
    simp only [horocycleData,hL,s]
    field_simp [hD.ne']
  let M (a : Δ) := A⁻¹*((a⁻¹ : Δ):SL(2,ℝ))
  let N (a : Δ) := M a*S
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  let q (a : Δ) := originKleinPole (N a)
  let U (a : Δ) := kleinActionDenom g (q a)
  have hM (a : Δ) : N a*S⁻¹ = M a := by simp [N,mul_assoc]
  have hpole (a : Δ) : kleinAction g (q a) = originKleinPole (M a) := by
    rw [←hM a,originKleinPole_precompose]
  have hdec (a : Δ) : U a*originKleinDecoration (M a) = 2*originKleinDecoration (N a) := by
    have h := originKleinDecoration_precompose S (N a)
    rwa [hM a] at h
  have hq (a : Δ) : ‖q a‖ ≤ 1 := (originKleinPole_norm (N a)).le
  have hU (a : Δ) : 0 < U a := kleinActionDenom_pos_closed g (q a) (hq a)
  have hPlane (a : Δ) : U a*B (originKleinPole (M a)) =
      2*(s*((N a 1 0)^2 * originKleinDecoration (N a))) := by
    have h := actual_finite_folded_tile_plane t R j S (finiteOriginKleinChart_mk t R v) 1 (q a) (hq a)
    change kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ ((↑(1:Δ):SL(2,ℝ))*S)) (q a) *
      finiteOriginKleinTilePlane t R ((↑(1:Δ):SL(2,ℝ))*S)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((↑(1:Δ):SL(2,ℝ))*S)) (q a)) =
        2*((horocycleData L).1*(1-(q a).im)) at h
    simp only [Subgroup.coe_one,one_mul,hFoldSize] at h
    change U a*finiteOriginKleinTilePlane t R S (kleinAction g (q a)) = 2*(s*(1-(q a).im)) at h
    rw [hpole,←hB] at h
    rw [originPole_complement (N a)] at h
    exact h
  have hCoeff (a : Δ) : 1 ≤ s*(N a 1 0)^2 := by
    have he := actual_origin_klein_deck_le_atlas_plane t R hN (v,1) a
    change originKleinDecoration (M a) ≤ B (originKleinPole (M a)) at he
    have hh := mul_le_mul_of_nonneg_left he (hU a).le
    rw [hdec,hPlane] at hh
    have hPos : 0 < 2*originKleinDecoration (N a) := by positivity [originKleinDecoration_pos (N a)]
    apply le_of_mul_le_mul_left _ hPos
    convert hh using 1 <;> ring
  obtain ⟨a,ha⟩ := actual_finite_klein_decorated_corner_has_site t R v (1:Δ) 0 (Or.inl (by decide))
  have hAt : B (originKleinPole (M a)) = originKleinDecoration (M a) := by
    change originKleinPole (M a) = finiteOriginKleinTileCorner t R (v,1) 0 at ha
    rw [show B (originKleinPole (M a)) = finiteOriginKleinWeight t R (originKleinPole (M a)) by
      rw [ha]
      exact finiteOriginKleinTilePlane_eval t R _ 0]
    exact finiteOriginKleinWeight_at_site t R a
  have hEq : s*(N a 1 0)^2 = 1 := by
    have he := hPlane a
    rw [hAt,hdec] at he
    have hPos : (2*originKleinDecoration (N a)) ≠ 0 :=
      (mul_pos (by norm_num) (originKleinDecoration_pos _)).ne'
    apply mul_left_cancel₀ hPos
    convert he.symm using 1 <;> ring
  have hC (b : Δ) : N b 1 0 ≠ 0 := by
    intro h
    have he := hCoeff b
    norm_num [h] at he
  constructor
  · intro b z hz
    change (N b • z).im ≤ s
    rw [folded_mobius_height,hz,mul_one]
    have hSq : 0 < (N b 1 0)^2 := sq_pos_of_ne_zero (hC b)
    have hDen : 0 < (N b 1 0*z.re+N b 1 1)^2+(N b 1 0)^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) hSq
    exact (div_le_iff₀ hDen).mpr ((hCoeff b).trans (by nlinarith only [mul_nonneg hs.le (sq_nonneg (N b 1 0*z.re+N b 1 1))]))
  · let z : ℍ := ⟨⟨-N a 1 1/N a 1 0,1⟩,one_pos⟩
    refine ⟨a,z,rfl,?_⟩
    change (N a • z).im = s
    rw [folded_mobius_height,show z.im = 1 from rfl,mul_one]
    have hR : N a 1 0*z.re+N a 1 1 = 0 := by
      change N a 1 0*(-N a 1 1/N a 1 0)+N a 1 1 = 0
      field_simp [hC a]
      ring
    rw [hR,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact (div_eq_iff (pow_ne_zero _ (hC a))).mpr hEq.symm

end WP.V5.Brownian.BC
