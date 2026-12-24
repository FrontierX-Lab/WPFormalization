import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalPositiveFan
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinIdealFrame
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullKleinFanGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShearTransition

/-! Every actual oriented ideal triangle is developed from the same
zero-infinity-unit physical frame by a genuine SL transformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- Every finite physical ideal point has its original real coordinate. -/
theorem actual_origin_finite_ideal_coordinate_exists (u : ℂ) (hu : ‖u‖ = 1)
    (hne : u ≠ Complex.I) : ∃ x : ℝ, finiteKleinIdeal x = u := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℝ))
  let C : Set ℂ := {u}
  have hS : (((kleinAction G⁻¹) '' C) \ {Complex.I}).Nonempty := by
    refine ⟨u,⟨u,rfl,?_⟩,hne⟩
    dsimp only [G]
    rw [map_one,inv_one,kleinAction_one_closed (by simpa using hu.le)]
  have hE : (actualOriginPositiveFanAbscissas 1 C).Nonempty := by
    unfold actualOriginPositiveFanAbscissas
    exact hS.image _
  obtain ⟨x,hx⟩ := hE
  have hUnit : ∀ v ∈ C, ‖v‖ = 1 := by
    intro v hv
    rw [show v = u from hv]
    exact hu
  have h := (actual_origin_positive_fan_abscissa_mem_iff 1 C hUnit x).mp hx
  rw [map_one,kleinAction_one_closed (by simpa using (finiteKleinIdeal_norm x).le)] at h
  exact ⟨x,h⟩

private def positive_ideal_affine_frame (r b : ℝ) (hr : 0 < r) : SL(2, ℝ) :=
  let s := Real.sqrt r
  ⟨!![s,b/s;0,s⁻¹], by
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    rw [Matrix.det_fin_two]
    simp [hs]⟩

private theorem positive_ideal_affine_frame_fixes_I (r b : ℝ) (hr : 0 < r) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (positive_ideal_affine_frame r b hr))
      Complex.I = Complex.I := by
  let Q := positive_ideal_affine_frame r b hr
  have he : Q⁻¹ 1 0 = 0 := by
    simp [Q,positive_ideal_affine_frame,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hh : Q⁻¹ 1 1 ≠ 0 := by
    simp [Q,positive_ideal_affine_frame,Matrix.SpecialLinearGroup.SL2_inv_expl,
      (Real.sqrt_pos.mpr hr).ne']
  rw [←(show originKleinPole Q⁻¹ =
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I by
      rw [originKleinPole_eq_actual_ideal_point,inv_inv])]
  apply Complex.ext
  · simp [originKleinPole,he]
  · change ((Q⁻¹ 1 1)^2-(Q⁻¹ 1 0)^2)/((Q⁻¹ 1 0)^2+(Q⁻¹ 1 1)^2) = Complex.I.im
    rw [he,zero_pow (by decide),zero_add,sub_zero,Complex.I_im,div_self (pow_ne_zero 2 hh)]

private theorem positive_ideal_affine_frame_applies (r b : ℝ) (hr : 0 < r) (x : ℝ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (positive_ideal_affine_frame r b hr))
      (finiteKleinIdeal x) = finiteKleinIdeal (b+r*x) := by
  let Q := positive_ideal_affine_frame r b hr
  let s := Real.sqrt r
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  let L : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hL₀ : L 1 0 = 1 := rfl
  have hL₁ : L 1 1 = -x := rfl
  have hL : originKleinPole L = finiteKleinIdeal x := by
    rw [originPole_eq_finiteKleinIdeal L (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  let N := L * Q⁻¹
  have hN₀ : N 1 0 = s⁻¹ := by
    simp [N,Q,L,positive_ideal_affine_frame,s,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  have hN₁ : N 1 1 = -(b/s) + (-x)*s := by
    simp [N,Q,L,positive_ideal_affine_frame,s,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) = _
  rw [←hL,←originKleinPole_precompose,
    originPole_eq_finiteKleinIdeal N (by rw [hN₀]; exact inv_ne_zero hs),hN₀,hN₁]
  congr 1
  rw [div_inv_eq_mul,show r = s^2 from (Real.sq_sqrt hr.le).symm]
  field_simp [hs]
  ring

/-- The standard cyclic vertices infinity, zero and one are carried to
any cyclic triple of true distinct physical ideal points. -/
theorem actual_origin_oriented_ideal_frame_exists (a b c : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hPos : 0 < orient a b c) :
    ∃ Q : SL(2, ℝ),
      let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
      K Complex.I = a ∧ K (finiteKleinIdeal 0) = b ∧ K (finiteKleinIdeal 1) = c := by
  obtain ⟨P,hP⟩ := actual_klein_ideal_frame_exists a ha
  let G := Matrix.SpecialLinearGroup.mapGL ℝ P
  let J := kleinAction G⁻¹
  have hAb : J b ≠ Complex.I := by
    intro hI
    have he := kleinAction_inv_closedDisk G⁻¹ (by simpa using hb.le : b ∈ closedBall (0 : ℂ) 1)
    change kleinAction G (J b) = b at he
    rw [hI,hP] at he
    rw [he] at hPos
    simp [orient] at hPos
  have hAc : J c ≠ Complex.I := by
    intro hI
    have he := kleinAction_inv_closedDisk G⁻¹ (by simpa using hc.le : c ∈ closedBall (0 : ℂ) 1)
    change kleinAction G (J c) = c at he
    rw [hI,hP] at he
    rw [he,orient_self_left] at hPos
    linarith
  have hI : J a = Complex.I := by
    rw [←hP]
    exact kleinAction_inv_closedDisk G (by simp)
  obtain ⟨x,hx⟩ := actual_origin_finite_ideal_coordinate_exists (J b)
    ((kleinAction_norm_one_iff G⁻¹ hb.le).mpr hb) hAb
  obtain ⟨y,hy⟩ := actual_origin_finite_ideal_coordinate_exists (J c)
    ((kleinAction_norm_one_iff G⁻¹ hc.le).mpr hc) hAc
  have hJ := (kleinAction_orient_sign_closed G⁻¹ a b c ha.le hb.le hc.le).1
  rw [show (G⁻¹).val.det = 1 by simp [G],one_pow,one_mul] at hJ
  have hOri : 0 < orient Complex.I (finiteKleinIdeal x) (finiteKleinIdeal y) := by
    rw [hx,hy,←hI]
    exact hJ.mpr hPos
  rw [orient_cyclic,orient_finiteIdeal_pair_infty] at hOri
  have hr : 0 < y-x := by
    apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 4)
    have h := (div_pos_iff_of_pos_right (by positivity : 0 < (1+x^2)*(1+y^2))).mp hOri
    simpa only [mul_comm] using h
  let F := positive_ideal_affine_frame (y-x) x hr
  refine ⟨P*F,?_,?_,?_⟩
  · rw [slKleinAction_mul_closed P F (by simp),positive_ideal_affine_frame_fixes_I,hP]
  · rw [slKleinAction_mul_closed P F (by simpa using (finiteKleinIdeal_norm 0).le),
      positive_ideal_affine_frame_applies,mul_zero,add_zero,hx]
    exact kleinAction_inv_closedDisk G⁻¹ (by simpa using hb.le)
  · rw [slKleinAction_mul_closed P F (by simpa using (finiteKleinIdeal_norm 1).le),
      positive_ideal_affine_frame_applies,mul_one,show x+(y-x)=y by ring,hy]
    exact kleinAction_inv_closedDisk G⁻¹ (by simpa using hc.le)

/-- In a true normalization of one triangle, the opposite physical vertex
is exactly the negative exponential of a real shear. Applying the literal
SL crossover produces the actual oppositely oriented neighboring frame. -/
theorem actual_origin_opposite_ideal_frame_shear (Q : SL(2, ℝ)) (a b d : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (hOri : 0 < orient b a d)
    (hA : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I = a)
    (hB : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal 0) = b) :
    ∃ s : ℝ,
      let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q * actualOriginShearTransition s))
      K Complex.I = b ∧ K (finiteKleinIdeal 0) = a ∧ K (finiteKleinIdeal 1) = d := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let J := kleinAction G⁻¹
  have hIa : J a = Complex.I := by
    rw [←hA]
    exact kleinAction_inv_closedDisk G (by simp)
  have hIb : J b = finiteKleinIdeal 0 := by
    rw [←hB]
    exact kleinAction_inv_closedDisk G (by simpa using (finiteKleinIdeal_norm 0).le)
  have hdI : J d ≠ Complex.I := by
    intro h
    have he : kleinAction G (J d) = d := kleinAction_inv_closedDisk G⁻¹ (by simpa using hd.le)
    rw [h,hA] at he
    rw [he,orient_self_right] at hOri
    linarith
  obtain ⟨x,hx⟩ := actual_origin_finite_ideal_coordinate_exists (J d)
    ((kleinAction_norm_one_iff G⁻¹ hd.le).mpr hd) hdI
  have he := (kleinAction_orient_sign_closed G⁻¹ b a d hb.le ha.le hd.le).1
  rw [show (G⁻¹).val.det = 1 by simp [G],one_pow,one_mul] at he
  have hNorm : 0 < orient (finiteKleinIdeal 0) Complex.I (finiteKleinIdeal x) := by
    rw [←hIb,←hIa,hx]
    exact he.mpr hOri
  rw [orient_cyclic _ _ _,orient_cyclic _ _ _,orient_finiteIdeal_pair_infty] at hNorm
  have hPos := (div_pos_iff_of_pos_right (by positivity : 0 < (1+x^2)*(1+(0:ℝ)^2))).mp hNorm
  have hxNeg : x < 0 := by linarith only [hPos]
  let s := Real.log (-x)
  have hs : -(Real.exp s / 1) = x := by rw [Real.exp_log (neg_pos.mpr hxNeg),div_one,neg_neg]
  have hSwap := actual_origin_shear_transition_swaps_edge_endpoints s
  refine ⟨s,?_,?_,?_⟩
  · rw [slKleinAction_mul_closed _ _ (by simp),hSwap.1,hB]
  · rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 0).le),hSwap.2,hA]
  · rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 1).le),
      actual_origin_shear_transition_finite_ideal s 1 one_ne_zero,hs,hx]
    exact kleinAction_inv_closedDisk G⁻¹ (by simpa using hd.le)

/-- The true opposite physical frame is propagated by the original
four-cusp determinant shear, in the exact orientation of the shared side. -/
theorem actual_origin_opposite_ideal_frame_eq_physical_shear (Q A B C D : SL(2, ℝ))
    (hOri : 0 < orient (originKleinPole B) (originKleinPole A) (originKleinPole D)) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    K Complex.I = originKleinPole A → K (finiteKleinIdeal 0) = originKleinPole B →
    K (finiteKleinIdeal 1) = originKleinPole C →
    let s := actualOriginPhysicalShear A B C D
    let K' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q * actualOriginShearTransition s))
    K' Complex.I = originKleinPole B ∧ K' (finiteKleinIdeal 0) = originKleinPole A ∧
      K' (finiteKleinIdeal 1) = originKleinPole D := by
  intro K hA hB hC
  obtain ⟨s,hOpp⟩ := actual_origin_opposite_ideal_frame_shear Q _ _ _
    (originKleinPole_norm A) (originKleinPole_norm B) (originKleinPole_norm D) hOri hA hB
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let J := kleinAction G⁻¹
  have hJ (M : SL(2, ℝ)) : originKleinPole (M*Q) = J (originKleinPole M) := by
    change originKleinPole (M*Q) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)⁻¹
      (originKleinPole M)
    simpa only [inv_inv,map_inv] using originKleinPole_precompose Q⁻¹ M
  have ha : originKleinPole (A*Q) = Complex.I := by
    rw [hJ,←hA]
    exact kleinAction_inv_closedDisk G (by simp)
  have hb : originKleinPole (B*Q) = finiteKleinIdeal 0 := by
    rw [hJ,←hB]
    exact kleinAction_inv_closedDisk G (by simpa using (finiteKleinIdeal_norm 0).le)
  have hc : originKleinPole (C*Q) = finiteKleinIdeal 1 := by
    rw [hJ,←hC]
    exact kleinAction_inv_closedDisk G (by simpa using (finiteKleinIdeal_norm 1).le)
  have hd : originKleinPole (D*Q) = finiteKleinIdeal (-Real.exp s) := by
    have hD := hOpp.2.2
    rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 1).le),
      actual_origin_shear_transition_finite_ideal s 1 one_ne_zero,div_one] at hD
    rw [hJ,←hD]
    exact kleinAction_inv_closedDisk G (by simpa using (finiteKleinIdeal_norm _).le)
  have hs := actual_origin_physical_shear_in_standard_frame (A*Q) (B*Q) (C*Q) (D*Q)
    (-Real.exp s) (neg_lt_zero.mpr (Real.exp_pos _)) ha hb hc hd
  rw [actual_origin_physical_shear_right_frame,neg_neg,Real.log_exp] at hs
  exact hs.symm ▸ hOpp

end WP.V5.Brownian.BC
