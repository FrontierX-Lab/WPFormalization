import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedRedCornerOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIdealRedAngles

/-! The true two red visits of a folded leaf contribute angular mass π
at their single shared ideal endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.RetainedSides

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- In the actual root development a folded leaf is one angular turn of
exactly π. The incoming and outgoing half-rays reach the same original
ideal cusp with respectively their right and left circle endpoints. -/
theorem actual_finite_folded_leaf_red_turning_mass_eq_pi (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels i).val
    let p := finiteOriginKleinTileCorner t R (v,d) 2
    ∃ (w : Vertex (.inl t.val)) (k : Fin 3) (y : ℍ) (δ σ : Δ),
      (AdjacentSides (.inl t.val) v 0 w k ∨ AdjacentSides (.inl t.val) w k v 0) ∧
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      let M := inFrame P (σ:SL(2,ℝ))
      let T := M*S
      let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p
      let r := q.re/(1-q.im)
      let φ (A : SL(2,ℝ)) := redArcAbscissaAngle (redArcPhysicalCenter A) (1/|A 1 0|) r
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) p = q ∧
      (((S • y).re < r ∧ r < (T • y).re ∧ φ M-φ M⁻¹ = Real.pi) ∨
        ((T • y).re < r ∧ r < (S • y).re ∧ φ M⁻¹-φ M = Real.pi)) := by
  intro Δ P v p
  obtain ⟨w,k,y,δ,σ,hAdj,hy,hQ,hI,_,hOrder,hLow,hTie⟩ :=
    actual_finite_folded_leaf_red_rays_meet_at_ideal_corner_with_frames t R hN i d
  let S := P⁻¹*(δ:SL(2,ℝ))
  let M := inFrame P (σ:SL(2,ℝ))
  let T := M*S
  let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p
  let r := q.re/(1-q.im)
  let E := klein ⁻¹' segment ℝ (klein y) p
  let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
  have hQI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
  have hpQ : p = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I := rfl
  have hQN : ‖q‖ = 1 := by
    have hQ' : q = originKleinPole (S*B)⁻¹ := by
      change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p = _
      rw [hpQ,originKleinPole_eq_actual_ideal_point,inv_inv]
      exact (slKleinAction_mul_closed S B hQI).symm
    rw [hQ']
    exact originKleinPole_norm _
  have hNorm : ‖p‖ = 1 := finiteOriginKleinTileCorner_norm t R (v,d) 2
  have hTrans (A : SL(2,ℝ))
      (hQ' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) p = q)
      (z : ℍ) (hz : klein z ∈ segment ℝ (klein (A • y)) q) : A⁻¹ • z ∈ E := by
    let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    have h := kleinAction_mem_segment_iff g (klein y) p (klein (A⁻¹ • z))
      (klein_norm_lt_one y).le hNorm.le (klein_norm_lt_one _).le
    rw [kleinAction_klein,kleinAction_klein] at h
    change klein (A • (A⁻¹ • z)) ∈ segment ℝ (klein (A • y)) (kleinAction g p) ↔ _ at h
    rw [smul_inv_smul,show kleinAction g p = q from hQ'] at h
    exact h.mp hz
  have hM : M 1 0 ≠ 0 := hLow
  have hI' : M⁻¹ 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hM
  have hAct (z : ℍ) : T • z = M • (S • z) := mul_smul _ _ _
  have hMassS (z : ℍ) (hz : klein z ∈ segment ℝ (klein (S • y)) q) :
      (z.re-redArcPhysicalCenter M)^2+z.im^2 = (1/|M 1 0|)^2 := by
    have hZ := hTrans S rfl z hz
    have h := hTie (S⁻¹ • z) hZ
    change (T • (S⁻¹ • z)).im = (S • (S⁻¹ • z)).im at h
    rw [hAct,smul_inv_smul] at h
    exact redArc_circle_eq_of_actual_height_tie M hM z h
  have hMassT (z : ℍ) (hz : klein z ∈ segment ℝ (klein (T • y)) q) :
      (z.re-redArcPhysicalCenter M⁻¹)^2+z.im^2 = (1/|M⁻¹ 1 0|)^2 := by
    have hZ := hTrans T hQ z hz
    have h := hTie (T⁻¹ • z) hZ
    change (T • (T⁻¹ • z)).im = (S • (T⁻¹ • z)).im at h
    rw [smul_inv_smul] at h
    have ze : M⁻¹ • z = S • (T⁻¹ • z) := by
      conv_lhs => rw [←smul_inv_smul T z,hAct,inv_smul_smul]
    exact redArc_circle_eq_of_actual_height_tie M⁻¹ hI' z (by rw [ze,←h])
  have hA := redArc_ideal_ray_endpoint_angle (S • y) q hQN hI
    (redArcPhysicalCenter M) (1/|M 1 0|) (one_div_pos.mpr (abs_pos.mpr hM)) hMassS
  have hB := redArc_ideal_ray_endpoint_angle (T • y) q hQN hI
    (redArcPhysicalCenter M⁻¹) (1/|M⁻¹ 1 0|) (one_div_pos.mpr (abs_pos.mpr hI')) hMassT
  refine ⟨w,k,y,δ,σ,hAdj,hy,hQ,?_⟩
  rcases hOrder with ⟨hS,hT⟩ | ⟨hT,hS⟩
  · refine .inl ⟨hS,hT,?_⟩
    change redArcAbscissaAngle (redArcPhysicalCenter M) (1/|M 1 0|) r -
      redArcAbscissaAngle (redArcPhysicalCenter M⁻¹) (1/|M⁻¹ 1 0|) r = Real.pi
    rw [hA.1 hS,hB.2 hT]
    ring
  · refine .inr ⟨hT,hS,?_⟩
    change redArcAbscissaAngle (redArcPhysicalCenter M⁻¹) (1/|M⁻¹ 1 0|) r -
      redArcAbscissaAngle (redArcPhysicalCenter M) (1/|M 1 0|) r = Real.pi
    rw [hB.1 hT,hA.2 hS]
    ring

end WP.V5.Brownian.BC
