import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalSeamContacts

/-! At two actual positive faces joined by a physical edge, the parent
type is strictly smaller than the sum of the child angles in the
original BC coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

private theorem lower_right_of_standard_pole (M : SL(2, ℝ)) (x : ℝ)
    (h : originKleinPole M = finiteKleinIdeal x) :
    M 1 1 = -x * M 1 0 := by
  have hM : M 1 0 ≠ 0 := by
    intro h₀
    have hD := M.det_coe
    rw [Matrix.det_fin_two,h₀,mul_zero,sub_zero] at hD
    have hD₁ := right_ne_zero_of_mul_eq_one hD
    have hI : originKleinPole M = Complex.I := by
      apply Complex.ext <;> simp [originKleinPole,h₀,div_self (pow_ne_zero 2 hD₁)]
    exact finiteKleinIdeal_ne_infty x (h.symm.trans hI)
  have hCoord (y : ℝ) :
      (finiteKleinIdeal y).re / (1 - (finiteKleinIdeal y).im) = y := by
    have hD : 0 < 1+y^2 := by positivity
    simp only [finiteKleinIdeal]
    field_simp [hD.ne']
    ring
  rw [originPole_eq_finiteKleinIdeal M hM] at h
  have he := congrArg (fun u : ℂ => u.re/(1-u.im)) h
  rw [hCoord,hCoord] at he
  have hMul := congrArg (fun y : ℝ => y * M 1 0) he
  simp only [neg_mul,div_mul_cancel₀ _ hM] at hMul
  linarith only [hMul]

local notation "K(" Q ")" => kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)

private theorem origin_pole_mul_of_frame (A Q : SL(2, ℝ)) (x : ℂ) (hx : x ∈ closedBall 0 1)
    (h : originKleinPole A = K(Q) x) : originKleinPole (A*Q) = x := by
  rw [show A*Q = A*(Q⁻¹)⁻¹ by rw [inv_inv],originKleinPole_precompose,h,map_inv]
  exact kleinAction_inv_closedDisk _ hx

private theorem actual_origin_physical_seam_arg_of_frames {Γ : Subgroup SL(2, ℝ)}
    (P Q U : SL(2, ℝ)) (z w : ℍ) (a b c : Γ)
    (hA : originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) = K(Q) Complex.I)
    (hB : originKleinPole (P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ))) = K(Q) (finiteKleinIdeal 0))
    (hC : originKleinPole (P⁻¹ * ((c⁻¹ : Γ) : SL(2, ℝ))) = K(Q) (finiteKleinIdeal 1))
    (hZero : K(U) (finiteKleinIdeal 0) = K(Q) (finiteKleinIdeal 0))
    (hOne : K(U) (finiteKleinIdeal 1) = K(Q) Complex.I)
    (hZa : ActualOriginNearest Γ P z a) (hZb : ActualOriginNearest Γ P z b)
    (hZc : ActualOriginNearest Γ P z c)
    (hWa : ActualOriginNearest Γ P w a) (hWb : ActualOriginNearest Γ P w b)
    (hWc : 1 / ((P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) • w).im <
      1 / ((P⁻¹ * ((c⁻¹ : Γ) : SL(2, ℝ))) • w).im) :
    let v := actualOriginCenterAngles (U⁻¹ • w)
    Complex.arg ((Q⁻¹ • z : ℍ) : ℂ) < v.1+v.2 := by
  intro v
  let M (p : Γ) := P⁻¹ * ((p⁻¹ : Γ) : SL(2, ℝ))
  let T := Q⁻¹ * U
  let z₀ := Q⁻¹ • z
  let w₀ := U⁻¹ • w
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hF (x : ℝ) : finiteKleinIdeal x ∈ closedBall (0 : ℂ) 1 := by
    simpa using (finiteKleinIdeal_norm x).le
  have hAP := origin_pole_mul_of_frame (M a) Q Complex.I hI hA
  have hBP := origin_pole_mul_of_frame (M b) Q _ (hF 0) hB
  have hCP := origin_pole_mul_of_frame (M c) Q _ (hF 1) hC
  have hAl : (M a * Q) 1 0 = 0 := by
    by_contra h₀
    rw [originPole_eq_finiteKleinIdeal _ h₀] at hAP
    exact finiteKleinIdeal_ne_infty _ hAP
  have hBl : (M b * Q) 1 1 = 0 := by
    simpa using lower_right_of_standard_pole _ 0 hBP
  have hCl : (M c * Q) 1 1 = -(M c * Q) 1 0 := by
    simpa using lower_right_of_standard_pole _ 1 hCP
  have hT0 : K(T) (finiteKleinIdeal 0) = finiteKleinIdeal 0 := by
    rw [show T = Q⁻¹ * U from rfl,slKleinAction_mul_closed _ _ (hF 0),hZero,map_inv]
    exact kleinAction_inv_closedDisk _ (hF 0)
  have hT1 : K(T) (finiteKleinIdeal 1) = Complex.I := by
    rw [show T = Q⁻¹ * U from rfl,slKleinAction_mul_closed _ _ (hF 1),hOne,map_inv]
    exact kleinAction_inv_closedDisk _ hI
  have hZ (p : Γ) : (M p * Q) • z₀ = M p • z := by
    rw [show z₀ = Q⁻¹ • z from rfl,mul_smul,smul_inv_smul]
  have hW (p : Γ) : (M p * Q) • (T • w₀) = M p • w := by
    have hMove : T • w₀ = Q⁻¹ • w := by
      change (Q⁻¹ * U) • (U⁻¹ • w) = _
      rw [mul_smul,smul_inv_smul]
    rw [hMove,mul_smul,smul_inv_smul]
  refine actual_origin_child_angles_of_matching_seam_endpoints
    (M a*Q) (M b*Q) (M c*Q) T z₀ w₀ hT0 hT1 hAl hBl hCl ?_ ?_ ?_ ?_
  · rw [hZ,hZ]
    exact (hZa b).antisymm (hZb a)
  · rw [hW,hW]
    exact (hWa b).antisymm (hWb a)
  · rw [hZ,hZ]
    exact (hZa c).antisymm (hZc a)
  · rwa [hW,hW]

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Pos" => ActualOriginPositiveFanCell S i

private def liftedCornerFrame (t : Pos) (g : Γ) (j : Fin 3) : SL(2, ℝ) :=
  (g : SL(2, ℝ)) * actualOriginCyclicCornerFrame S i (.inl t) j

private theorem liftedCornerFrame_vertices (t : Pos) (g : Γ) (j : Fin 3) :
    let Q := liftedCornerFrame S i t g j
    let V := actualOriginLiftedFanVertex S i ((.inl t : Cell),g)
    K(Q) (finiteKleinIdeal 0) = V j ∧ K(Q) (finiteKleinIdeal 1) = V (j+1) ∧
      K(Q) Complex.I = V (j+2) := by
  intro Q V
  let F := actualOriginCyclicCornerFrame S i (.inl t) j
  have hF := actual_origin_cyclic_corner_frame_spec S i (.inl t) j
  have hMem (x : ℝ) : finiteKleinIdeal x ∈ closedBall (0 : ℂ) 1 := by
    simpa using (finiteKleinIdeal_norm x).le
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have h (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) (l : Fin 3)
      (he : K(F) x = actualOriginQuotientFanVertex S i (.inl t) l) : K(Q) x = V l := by
    rw [show Q = (g : SL(2, ℝ))*F from rfl,slKleinAction_mul_closed _ _ hx,he]
    exact (actual_origin_lifted_fan_vertex_eq_deck S i (.inl t) g l).symm
  exact ⟨h _ (hMem 0) _ hF.1,h _ (hMem 1) _ hF.2.1,h _ hI _ hF.2.2⟩

private theorem liftedCornerFrame_center (t : Pos) (g : Γ) (j : Fin 3) :
    (liftedCornerFrame S i t g j)⁻¹ • (g • actualOriginPositiveCenterLift S i t.1) =
      (actualOriginCyclicCornerFrame S i (.inl t) j)⁻¹ •
        actualOriginPositiveCenterLift S i t.1 := by
  change ((g : SL(2, ℝ)) * actualOriginCyclicCornerFrame S i (.inl t) j)⁻¹ •
    ((g : SL(2, ℝ)) • actualOriginPositiveCenterLift S i t.1) = _
  rw [mul_inv_rev,mul_smul,inv_smul_smul]

private theorem origin_cyclic_turn_arg (z : ℍ) :
    Complex.arg ((actualOriginIdealCyclicTurn • z : ℍ) : ℂ) =
      (actualOriginCenterAngles z).1 := by
  have hDen : (1-(z : ℂ)) ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.one_im,Complex.zero_im,zero_sub,neg_eq_zero] at he
    exact z.im_pos.ne' he
  have hR : ((actualOriginIdealCyclicTurn • z : ℍ) : ℂ) = (1-(z : ℂ))⁻¹ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [actualOriginIdealCyclicTurn,neg_add_eq_sub,one_div,Complex.ofReal_neg]
  rw [hR,Complex.inv_def]
  have hForm : (starRingEnd ℂ) (1-(z : ℂ)) * ((Complex.normSq (1-(z : ℂ)))⁻¹ : ℝ) =
      ((Complex.normSq (1-(z : ℂ)))⁻¹ : ℝ) * (1 - star (z : ℂ)) := by
    simp only [map_sub,map_one,starRingEnd_apply]
    ac_rfl
  rw [hForm,Complex.arg_real_mul _ (inv_pos.mpr (Complex.normSq_pos.mpr hDen))]
  rfl

/-- An actual positive child attached to the parent across the right
side satisfies the strict original BC incoming inequality. -/
theorem actual_origin_lifted_right_child_strict_angle
    (h : let _ := S.discrete; let _ := S.free; ActualOriginCubicContacts Γ P)
    (t u : Pos) (g k : Γ) (j l : Fin 3)
    (hOpp : ActualOriginOppositeLiftedSides S i (((.inl t : Cell), g), j + 2)
      (((.inl u : Cell), k), l)) :
    (actualOriginPositiveCellAngles S i t j).2 <
      (actualOriginPositiveCellAngles S i u l).1 + (actualOriginPositiveCellAngles S i u l).2 := by
  let Q := liftedCornerFrame S i t g j
  let U := liftedCornerFrame S i u k l
  let V := actualOriginLiftedFanVertex S i ((.inl t : Cell),g)
  let W := actualOriginLiftedFanVertex S i ((.inl u : Cell),k)
  have hQ := liftedCornerFrame_vertices S i t g j
  have hU := liftedCornerFrame_vertices S i u k l
  have hj₀ : j+2+1 = j := by fin_cases j <;> decide
  have hj₁ : j+2+2 = j+1 := by fin_cases j <;> decide
  have hA : W l = V (j+2+1) := hOpp.1
  have hB : W (l+1) = V (j+2) := hOpp.2
  rw [hj₀] at hA
  obtain ⟨a,b,c,ha,hb,hc,hZa,hZb,hZc,hWa,hWb,hWc⟩ :=
    actual_origin_opposite_positive_contacts S i h t u g k (j+2) l hOpp
  change originKleinPole (P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ))) = V (j+2+1) at hb
  change originKleinPole (P⁻¹ * ((c⁻¹ : Γ) : SL(2, ℝ))) = V (j+2+2) at hc
  rw [hj₀] at hb
  rw [hj₁] at hc
  have h := actual_origin_physical_seam_arg_of_frames P Q U
    (g • actualOriginPositiveCenterLift S i t.1) (k • actualOriginPositiveCenterLift S i u.1)
    a b c (ha.trans hQ.2.2.symm) (hb.trans hQ.1.symm) (hc.trans hQ.2.1.symm)
    (hU.1.trans (hA.trans hQ.1.symm)) (hU.2.1.trans (hB.trans hQ.2.2.symm))
    hZa hZb hZc hWa hWb hWc
  dsimp only [Q,U] at h
  rw [liftedCornerFrame_center,liftedCornerFrame_center] at h
  exact h

/-- Rotation of the same physical seam makes the left child satisfy
the strict original BC incoming inequality as well. -/
theorem actual_origin_lifted_left_child_strict_angle
    (h : let _ := S.discrete; let _ := S.free; ActualOriginCubicContacts Γ P)
    (t u : Pos) (g k : Γ) (j l : Fin 3)
    (hOpp : ActualOriginOppositeLiftedSides S i (((.inl t : Cell), g), j + 1)
      (((.inl u : Cell), k), l)) :
    (actualOriginPositiveCellAngles S i t j).1 <
      (actualOriginPositiveCellAngles S i u l).1 + (actualOriginPositiveCellAngles S i u l).2 := by
  let F := liftedCornerFrame S i t g j
  let R := actualOriginIdealCyclicTurn
  let Q := F * R⁻¹
  let U := liftedCornerFrame S i u k l
  let V := actualOriginLiftedFanVertex S i ((.inl t : Cell),g)
  let W := actualOriginLiftedFanVertex S i ((.inl u : Cell),k)
  have hF := liftedCornerFrame_vertices S i t g j
  have hU := liftedCornerFrame_vertices S i u k l
  have hR := actual_origin_ideal_cyclic_turn_vertices
  have hj : j+1+1 = j+2 := by fin_cases j <;> decide
  have hj₀ : j+1+2 = j := by fin_cases j <;> decide
  have hA : W l = V (j+1+1) := hOpp.1
  have hB : W (l+1) = V (j+1) := hOpp.2
  rw [hj] at hA
  have hForm (x y : ℂ) (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
      (he : K(R) y = x) : K(Q) x = K(F) y := by
    rw [show Q = F * R⁻¹ from rfl,slKleinAction_mul_closed _ _ hx,←he,map_inv,
      kleinAction_inv_closedDisk _ hy]
  have hMem (x : ℝ) : finiteKleinIdeal x ∈ closedBall (0 : ℂ) 1 := by
    simpa using (finiteKleinIdeal_norm x).le
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hQ₀ : K(Q) (finiteKleinIdeal 0) = V (j+2) :=
    (hForm _ _ (hMem 0) hI hR.1).trans hF.2.2
  have hQ₁ : K(Q) (finiteKleinIdeal 1) = V j :=
    (hForm _ _ (hMem 1) (hMem 0) hR.2.1).trans hF.1
  have hQI : K(Q) Complex.I = V (j+1) :=
    (hForm _ _ hI (hMem 1) hR.2.2).trans hF.2.1
  obtain ⟨a,b,c,ha,hb,hc,hZa,hZb,hZc,hWa,hWb,hWc⟩ :=
    actual_origin_opposite_positive_contacts S i h t u g k (j+1) l hOpp
  change originKleinPole (P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ))) = V (j+1+1) at hb
  change originKleinPole (P⁻¹ * ((c⁻¹ : Γ) : SL(2, ℝ))) = V (j+1+2) at hc
  rw [hj] at hb
  rw [hj₀] at hc
  have h := actual_origin_physical_seam_arg_of_frames P Q U
    (g • actualOriginPositiveCenterLift S i t.1) (k • actualOriginPositiveCenterLift S i u.1)
    a b c (ha.trans hQI.symm) (hb.trans hQ₀.symm) (hc.trans hQ₁.symm)
    (hU.1.trans (hA.trans hQ₀.symm)) (hU.2.1.trans (hB.trans hQI.symm))
    hZa hZb hZc hWa hWb hWc
  change Complex.arg (((F * R⁻¹)⁻¹ • (g • actualOriginPositiveCenterLift S i t.1) : ℍ) : ℂ) <
    (actualOriginCenterAngles (U⁻¹ • (k • actualOriginPositiveCenterLift S i u.1))).1 +
      (actualOriginCenterAngles (U⁻¹ • (k • actualOriginPositiveCenterLift S i u.1))).2 at h
  dsimp only [F,U] at h
  rw [mul_inv_rev,inv_inv,mul_smul,liftedCornerFrame_center,liftedCornerFrame_center,
    origin_cyclic_turn_arg] at h
  exact h

end WP.V5.Brownian.BC
