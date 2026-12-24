import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedIdealFrame
import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer

/-! The original free deck action does not reverse the endpoints of a true
ideal side while leaving that same side setwise fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

private theorem actual_origin_swap_reference_edge_square (G : SL(2, ℝ)) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G)
    K Complex.I = finiteKleinIdeal 0 → K (finiteKleinIdeal 0) = Complex.I → G*G = -1 := by
  intro K hA hB
  have h₀ : G 1 0 ≠ 0 := by
    intro he
    exact finiteKleinIdeal_ne_infty 0 (hA.symm.trans ((kleinAction_I_iff_lower_zero G).mpr he))
  have hG : G⁻¹ 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simpa using h₀
  have hPole : originKleinPole G⁻¹ = finiteKleinIdeal 0 := by
    rw [originKleinPole_eq_actual_ideal_point,inv_inv]
    exact hA
  rw [originPole_eq_finiteKleinIdeal G⁻¹ hG] at hPole
  let x := -(G⁻¹ 1 1 / G⁻¹ 1 0)
  have hx : x = 0 := by
    have he := congrArg Complex.re hPole
    change 2*x/(1+x^2) = (finiteKleinIdeal 0).re at he
    rw [show (finiteKleinIdeal 0).re = 0 by norm_num [finiteKleinIdeal]] at he
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by positivity))).resolve_left
      (by norm_num)
  have h00 : G 0 0 = 0 := by
    change -(G⁻¹ 1 1 / G⁻¹ 1 0) = 0 at hx
    have he := ((div_eq_zero_iff.mp (neg_eq_zero.mp hx)).resolve_right hG)
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl] at he
    exact he
  let T := actualOriginShearTransition 0
  have hT := (actual_origin_shear_transition_swaps_edge_endpoints (0 : ℝ)).1
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hFix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (G*T)) Complex.I = Complex.I := by
    rw [slKleinAction_mul_closed _ _ hI]
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
        (actualOriginShearTransition 0)) Complex.I) = _
    rw [hT]
    exact hB
  have h11 : G 1 1 = 0 := by
    have he := (kleinAction_I_iff_lower_zero (G*T)).mp hFix
    simpa [T,actualOriginShearTransition,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two] using he
  have hd := G.det_coe
  rw [Matrix.det_fin_two,h00,h11,zero_mul,zero_sub] at hd
  have hc : G 0 1 * G 1 0 = -1 := by linarith only [hd]
  apply Subtype.ext
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.SpecialLinearGroup.coe_neg,Matrix.SpecialLinearGroup.coe_one,
    h00,h11,hc,mul_comm (G 1 0) (G 0 1)]

/-- Even with a common change of frame, a genuine free deck element
cannot exchange the two ends of the same oriented physical side. -/
theorem actual_origin_deck_cannot_swap_ideal_side (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (g : Γ) (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hABC : 0 < orient a b c) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))
    ¬(K a = b ∧ K b = a) := by
  intro K hSwap
  obtain ⟨Q,hQ⟩ := actual_origin_oriented_ideal_frame_exists a b c ha hb hc hABC
  let H := (g : SL(2, ℝ))
  let R := Q⁻¹*H*Q
  let J := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have h₀ : finiteKleinIdeal 0 ∈ closedBall (0 : ℂ) 1 := by simpa using (finiteKleinIdeal_norm 0).le
  have hR (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R) w =
        kleinAction J⁻¹ (K (kleinAction J w)) := by
    rw [show R = Q⁻¹*(H*Q) by dsimp only [R]; group,
      slKleinAction_mul_closed _ _ hw,slKleinAction_mul_closed _ _ hw,map_inv]
  have hQa : kleinAction J Complex.I = a := hQ.1
  have hQb : kleinAction J (finiteKleinIdeal 0) = b := hQ.2.1
  have hR₀ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R) Complex.I = finiteKleinIdeal 0 := by
    rw [hR _ hI,hQa,hSwap.1,←hQb,kleinAction_inv_closedDisk _ h₀]
  have hR₁ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R) (finiteKleinIdeal 0) = Complex.I := by
    rw [hR _ h₀,hQb,hSwap.2,←hQa,kleinAction_inv_closedDisk _ hI]
  have hSq := actual_origin_swap_reference_edge_square R hR₀ hR₁
  have hEq : H*H = Q*(R*R)*Q⁻¹ := by dsimp only [R]; group
  rw [hSq,mul_neg,mul_one,neg_mul,mul_inv_cancel] at hEq
  have hFix : (g*g) • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (H*H) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [hEq,WP.Geometry.HyperbolicModel.Axial.neg_smul,one_smul]
  have hId : g*g = 1 := IsCancelSMul.eq_one_of_smul hFix
  have hId' : H*H = 1 := congrArg Subtype.val hId
  have he : ((-1 : SL(2, ℝ)) 0 0) = (1 : SL(2, ℝ)) 0 0 :=
    congrArg (fun M : SL(2, ℝ) => M 0 0) (hEq.symm.trans hId')
  norm_num [Matrix.SpecialLinearGroup.coe_neg,Matrix.SpecialLinearGroup.coe_one] at he

end WP.V5.Brownian.BC
