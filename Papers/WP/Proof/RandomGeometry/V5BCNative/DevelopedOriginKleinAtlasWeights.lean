import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinBoundaryWeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangle

/-! The common boundary weight on the three ideal vertices of every original lifted tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier

/-- The common origin boundary weight on the actual finite realization. -/
def finiteOriginKleinWeight (t : StrictFiniteTree 0) (R : FiniteRealization t.val) : ℂ → ℝ :=
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  originKleinBoundaryWeight R.cusps.lift.group (R.cusps.atlas.scaling (R.cusps.labels i))

theorem finiteOriginKleinWeight_at_site (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let M := A⁻¹*((a⁻¹:R.cusps.lift.group):SL(2,ℝ))
    finiteOriginKleinWeight t R (originKleinPole M) = originKleinDecoration M := by
  intro i A M
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  exact originKleinBoundaryWeight_at_site Δ A _ (atlas_generator_primitive Δ R.cusps.atlas _)
    (atlas_generator_signed_frame Δ R.cusps.atlas _) a

theorem finiteOriginKleinWeight_smul (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : R.cusps.lift.group) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (d:SL(2,ℝ))
    kleinActionDenom g q * finiteOriginKleinWeight t R (kleinAction g q) =
      2*finiteOriginKleinWeight t R q := by
  intro g
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  exact originKleinBoundaryWeight_smul Δ A _ (atlas_generator_primitive Δ R.cusps.atlas _)
    (atlas_generator_signed_frame Δ R.cusps.atlas _) d q hq

private theorem originKleinFrame_pole_decoration_of_mk_eq {P Q : SL(2,ℝ)}
    (h : (QuotientGroup.mk P:PSL2) = QuotientGroup.mk Q) :
    originKleinPole P⁻¹ = originKleinPole Q⁻¹ ∧
      originKleinDecoration P⁻¹ = originKleinDecoration Q⁻¹ := by
  have he (z : ℍ) : 1/(Q⁻¹ • z).im = 1/(P⁻¹ • z).im := by
    rw [←mk_smul Q⁻¹,←mk_smul P⁻¹,QuotientGroup.mk_inv,QuotientGroup.mk_inv,h]
  obtain ⟨hp,hd⟩ := originKleinPole_eq_of_scaled_height P⁻¹ Q⁻¹ one_pos he
  exact ⟨hp,by simpa only [one_mul] using hd.symm⟩

private theorem triangleCornerSL_pole (S : SL(2,ℝ)) (j : Fin 3) :
    originKleinPole (S*triangleCornerSL j)⁻¹ =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner j) := by
  rw [originKleinPole_eq_actual_ideal_point,inv_inv,←triangleCornerSL_klein_I]
  have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  exact slKleinAction_mul_closed _ _ hI

private theorem actual_finite_atlas_origin_weight (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) (S : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    cubicOriginHeight L j * finiteOriginKleinWeight t R
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner j)) =
      originKleinDecoration (S*triangleCornerSL j)⁻¹ := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro L
  obtain ⟨U,a,hU,hPole,hDec⟩ := actual_finite_origin_site_klein_corner t R v j hj
  have hFrame : (QuotientGroup.mk (S*triangleCornerSL j):PSL2) = QuotientGroup.mk U := by
    rw [QuotientGroup.mk_mul,triangleCornerSL_mk,hS,hU]
  obtain ⟨he,hD⟩ := originKleinFrame_pole_decoration_of_mk_eq hFrame
  rw [←triangleCornerSL_pole,he,originKleinPole_eq_actual_ideal_point,inv_inv,←hPole,
    finiteOriginKleinWeight_at_site,hD,hDec]

/-- Each decorated corner of every original translated triangle carries its exact
model height, transformed with the physical Klein projective denominator. -/
theorem actual_finite_translated_origin_corner_weight (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) (S : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v) (d : R.cusps.lift.group) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let g := Matrix.SpecialLinearGroup.mapGL ℝ ((d:SL(2,ℝ))*S)
    kleinActionDenom g (triangleKleinCorner j) * (cubicOriginHeight L j *
      finiteOriginKleinWeight t R (kleinAction g (triangleKleinCorner j))) =
      2*originKleinDecoration (triangleCornerSL j)⁻¹ := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro L g
  let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner j)
  let p := triangleKleinCorner j
  let B := (d:SL(2,ℝ))*S
  let gd := Matrix.SpecialLinearGroup.mapGL ℝ (d:SL(2,ℝ))
  let h := cubicOriginHeight L j
  have hq : ‖q‖ ≤ 1 := by
    change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner j)‖ ≤ 1
    rw [←triangleCornerSL_pole,originKleinPole_norm]
  have hDenom : 0 < kleinActionDenom gd q := kleinActionDenom_pos_closed _ _ hq
  have pClosed : p ∈ Metric.closedBall (0:ℂ) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
  have hTile : kleinAction g p = kleinAction gd q := slKleinAction_mul_closed _ _ pClosed
  have hWeight := finiteOriginKleinWeight_smul t R d q hq
  have hSite := actual_finite_atlas_origin_weight t R v j hj S hS
  change h * finiteOriginKleinWeight t R q = originKleinDecoration (S*triangleCornerSL j)⁻¹ at hSite
  have hDec := originKleinDecoration_precompose (d:SL(2,ℝ)) (S*triangleCornerSL j)⁻¹
  rw [triangleCornerSL_pole,←mul_inv_rev,←mul_assoc] at hDec
  change kleinActionDenom gd q * originKleinDecoration (B*triangleCornerSL j)⁻¹ =
    2*originKleinDecoration (S*triangleCornerSL j)⁻¹ at hDec
  have he : h * finiteOriginKleinWeight t R (kleinAction g p) =
      originKleinDecoration (B*triangleCornerSL j)⁻¹ := by
    rw [hTile]
    apply mul_left_cancel₀ hDenom.ne'
    rw [mul_left_comm,hWeight,hDec,←hSite]
    ring
  rw [he]
  have h := originKleinDecoration_precompose B (triangleCornerSL j)⁻¹
  rw [show originKleinPole (triangleCornerSL j)⁻¹ = p by
    rw [originKleinPole_eq_actual_ideal_point,inv_inv,triangleCornerSL_klein_I],
    ←mul_inv_rev] at h
  exact h

/-- The actual folded leaf ideal point has zero original origin weight in
every deck-translated tile. -/
theorem actual_finite_translated_folded_corner_weight_zero (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (j : Fin (t.val.1.numLeaves+1))
    (S : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels j).val)
    (d : R.cusps.lift.group) :
    finiteOriginKleinWeight t R (kleinAction
      (Matrix.SpecialLinearGroup.mapGL ℝ ((d:SL(2,ℝ))*S)) Complex.I) = 0 := by
  let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I
  let gd := Matrix.SpecialLinearGroup.mapGL ℝ (d:SL(2,ℝ))
  have hq : ‖q‖ ≤ 1 := by
    change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I‖ ≤ 1
    rw [←inv_inv S,←originKleinPole_eq_actual_ideal_point,originKleinPole_norm]
  obtain ⟨U,hU,hOff⟩ := actual_finite_folded_leaf_klein_corner t R j
  have hEq : q = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U) Complex.I := by
    obtain ⟨he,_⟩ := originKleinFrame_pole_decoration_of_mk_eq (hS.trans hU.symm)
    rw [originKleinPole_eq_actual_ideal_point,originKleinPole_eq_actual_ideal_point,
      inv_inv,inv_inv] at he
    exact he
  have hZero : finiteOriginKleinWeight t R q = 0 := by
    rw [hEq]
    exact originKleinBoundaryWeight_off_sites _ _ _ hOff
  have h := finiteOriginKleinWeight_smul t R d q hq
  have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by norm_num [Metric.mem_closedBall,dist_eq_norm]
  rw [slKleinAction_mul_closed _ _ hI]
  change finiteOriginKleinWeight t R (kleinAction gd q) = 0
  rw [hZero,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (kleinActionDenom_pos_closed gd q hq).ne'

end WP.V5.Brownian.BC
