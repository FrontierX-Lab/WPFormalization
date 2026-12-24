import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalLambdaReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPositiveKleinFan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The normalized crossover of two adjacent ideal triangles is the true
SL transformation, and the resulting finite transition words are analytic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- The actual edge crossover in the frame with ordered side infinity-zero.
It takes the positive unit third point to the negative point of shear `s`. -/
def actualOriginShearTransition (s : ℝ) : SL(2, ℝ) :=
  ⟨!![0,-Real.exp (s/2); Real.exp (-(s/2)),0],by
    rw [Matrix.det_fin_two]
    norm_num
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]⟩

/-- On finite nonzero ideal points this actual crossover is the original
Möbius inversion with the shear-dependent physical scale. -/
theorem actual_origin_shear_transition_finite_ideal (s x : ℝ) (hx : x ≠ 0) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginShearTransition s))
      (finiteKleinIdeal x) = finiteKleinIdeal (-(Real.exp s / x)) := by
  let T := actualOriginShearTransition s
  let L : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hL₀ : L 1 0 = 1 := rfl
  have hL₁ : L 1 1 = -x := rfl
  have hPole : originKleinPole L = finiteKleinIdeal x := by
    rw [originPole_eq_finiteKleinIdeal L (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  let N := L * T⁻¹
  have hN₀ : N 1 0 = x * Real.exp (-(s/2)) := by
    simp [N,T,L,actualOriginShearTransition,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  have hN₁ : N 1 1 = Real.exp (s/2) := by
    simp [N,T,L,actualOriginShearTransition,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  have he := originKleinPole_precompose T L
  rw [hPole] at he
  change _ = _
  rw [←he,originPole_eq_finiteKleinIdeal N (by rw [hN₀]; exact mul_ne_zero hx (Real.exp_ne_zero _)),
    hN₀,hN₁]
  congr 2
  rw [Real.exp_neg]
  calc
    _ = Real.exp (s/2) * Real.exp (s/2) / x := by field_simp [hx,Real.exp_ne_zero]
    _ = _ := by rw [←Real.exp_add,show s/2+s/2 = s by ring]


private theorem origin_pole_eq_I_of_lower_left_zero (M : SL(2, ℝ)) (h : M 1 0 = 0) :
    originKleinPole M = Complex.I := by
  have hm := M.det_coe
  rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hm
  have hD : M 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hm
  apply Complex.ext <;> simp [originKleinPole,h,div_self (pow_ne_zero 2 hD)]

/-- The original oriented shear crossover exchanges the actual endpoints
of its common zero-infinity side. -/
theorem actual_origin_shear_transition_swaps_edge_endpoints (s : ℝ) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginShearTransition s))
    K Complex.I = finiteKleinIdeal 0 ∧ K (finiteKleinIdeal 0) = Complex.I := by
  intro K
  let T := actualOriginShearTransition s
  let J : SL(2, ℝ) := ⟨!![0,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
  have hT₀ : T⁻¹ 1 0 = -Real.exp (-(s/2)) := by
    simp [T,actualOriginShearTransition,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hT₁ : T⁻¹ 1 1 = 0 := by
    simp [T,actualOriginShearTransition,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hK₀ : K Complex.I = finiteKleinIdeal 0 := by
    rw [←(show originKleinPole T⁻¹ = K Complex.I by
      rw [originKleinPole_eq_actual_ideal_point,inv_inv]),
      originPole_eq_finiteKleinIdeal T⁻¹ (by rw [hT₀]; exact neg_ne_zero.mpr (Real.exp_ne_zero _)),
      hT₁,zero_div,neg_zero]
  have hJ : originKleinPole J = finiteKleinIdeal 0 := by
    rw [originPole_eq_finiteKleinIdeal J (by norm_num [J])]
    norm_num [J]
  have hJT : (J * T⁻¹) 1 0 = 0 := by
    simp [J,T,actualOriginShearTransition,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨hK₀,?_⟩
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (finiteKleinIdeal 0) = Complex.I
  rw [←hJ,←originKleinPole_precompose]
  exact origin_pole_eq_I_of_lower_left_zero _ hJT

/-- Every existing coefficient in the original normalized transition frame
is real analytic in the physical shear parameter. -/
theorem actual_origin_shear_transition_entries_analytic (i j : Fin 2) :
    AnalyticOnNhd ℝ (fun s : ℝ => actualOriginShearTransition s i j) Set.univ := by
  intro s _
  fin_cases i <;> fin_cases j
  · exact analyticAt_const
  · change AnalyticAt ℝ (fun s : ℝ => -Real.exp (s/2)) s
    fun_prop
  · change AnalyticAt ℝ (fun s : ℝ => Real.exp (-(s/2))) s
    fun_prop
  · exact analyticAt_const

/-- A finite word in literal side crossover and fixed oriented frame rotations. -/
def actualOriginShearFrameWord {k : ℕ} (W : List (SL(2, ℝ) × Fin k))
    (s : Fin k → ℝ) : SL(2, ℝ) :=
  (W.map fun w => w.1 * actualOriginShearTransition (s w.2)).prod

/-- Every entry of a finite actual shear transition word is analytic in
all its physical edge shear coordinates, including repeated crossings. -/
theorem actual_origin_shear_frame_word_entries_analytic {k : ℕ}
    (W : List (SL(2, ℝ) × Fin k)) (i j : Fin 2) :
    AnalyticOnNhd ℝ (fun s : Fin k → ℝ => actualOriginShearFrameWord W s i j) Set.univ := by
  intro s _
  induction W generalizing i j with
  | nil => exact analyticAt_const
  | cons w W ih =>
    have ha (a b : Fin 2) : AnalyticAt ℝ
        (fun x : Fin k → ℝ => actualOriginShearTransition (x w.2) a b) s :=
      (actual_origin_shear_transition_entries_analytic a b _ (Set.mem_univ _)).comp
        ((ContinuousLinearMap.proj w.2 : (Fin k → ℝ) →L[ℝ] ℝ).analyticAt s)
    have hm (a b : Fin 2) : AnalyticAt ℝ
        (fun x : Fin k → ℝ => (w.1 * actualOriginShearTransition (x w.2)) a b) s := by
      simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
      exact (analyticAt_const.mul (ha 0 b)).add (analyticAt_const.mul (ha 1 b))
    simp only [actualOriginShearFrameWord,List.map_cons,List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    convert ((hm i 0).mul (ih 0 j)).add ((hm i 1).mul (ih 1 j)) using 1
    funext x
    simp only [Pi.add_apply,Pi.mul_apply,actualOriginShearFrameWord,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]

private theorem origin_pole_lower_left_zero_of_eq_I (M : SL(2, ℝ))
    (h : originKleinPole M = Complex.I) : M 1 0 = 0 := by
  by_contra h₀
  rw [originPole_eq_finiteKleinIdeal M h₀] at h
  exact finiteKleinIdeal_ne_infty _ h

private theorem finite_ideal_real_coordinate (x : ℝ) :
    (finiteKleinIdeal x).re / (1 - (finiteKleinIdeal x).im) = x := by
  have hD : 0 < 1 + x^2 := by positivity
  simp only [finiteKleinIdeal]
  field_simp [hD.ne']
  ring

private theorem origin_pole_finite_row (M : SL(2, ℝ)) (x : ℝ)
    (h : originKleinPole M = finiteKleinIdeal x) : M 1 0 ≠ 0 ∧ M 1 1 = -x * M 1 0 := by
  have h₀ : M 1 0 ≠ 0 := by
    intro h₀
    rw [origin_pole_eq_I_of_lower_left_zero M h₀] at h
    exact finiteKleinIdeal_ne_infty x h.symm
  rw [originPole_eq_finiteKleinIdeal M h₀] at h
  have he := congrArg (fun u : ℂ => u.re/(1-u.im)) h
  rw [finite_ideal_real_coordinate,finite_ideal_real_coordinate] at he
  refine ⟨h₀,?_⟩
  have hE := congrArg (fun y : ℝ => y * M 1 0) he
  simp only [neg_mul,div_mul_cancel₀ _ h₀] at hE
  linarith only [hE]

/-- The original decorated shear equals the logarithm of the negative
opposite point in the exact infinity-zero-unit physical frame. -/
theorem actual_origin_physical_shear_in_standard_frame (A B C D : SL(2, ℝ)) (x : ℝ) (hx : x < 0)
    (hA : originKleinPole A = Complex.I) (hB : originKleinPole B = finiteKleinIdeal 0)
    (hC : originKleinPole C = finiteKleinIdeal 1) (hD : originKleinPole D = finiteKleinIdeal x) :
    actualOriginPhysicalShear A B C D = Real.log (-x) := by
  have hA₀ := origin_pole_lower_left_zero_of_eq_I A hA
  have hA₁ : A 1 1 ≠ 0 := by
    have he := A.det_coe
    rw [Matrix.det_fin_two,hA₀,mul_zero,sub_zero] at he
    exact right_ne_zero_of_mul_eq_one he
  obtain ⟨hB₀,hB₁⟩ := origin_pole_finite_row B 0 hB
  obtain ⟨hC₀,hC₁⟩ := origin_pole_finite_row C 1 hC
  obtain ⟨hD₀,hD₁⟩ := origin_pole_finite_row D x hD
  have hAC : actualOriginPhysicalLambda A C = |A 1 1| * |C 1 0| := by
    simp [actualOriginPhysicalLambda,hA₀,abs_mul]
  have hAD : actualOriginPhysicalLambda A D = |A 1 1| * |D 1 0| := by
    simp [actualOriginPhysicalLambda,hA₀,abs_mul]
  have hBC : actualOriginPhysicalLambda B C = |B 1 0| * |C 1 0| := by
    simp [actualOriginPhysicalLambda,hB₁,hC₁,abs_mul]
  have hBD : actualOriginPhysicalLambda B D = |B 1 0| * |D 1 0| * (-x) := by
    simp only [actualOriginPhysicalLambda,hB₁,hD₁,neg_zero,zero_mul,sub_zero,abs_mul,
      abs_neg,abs_of_neg hx]
    ring
  unfold actualOriginPhysicalShear
  rw [hAC,hAD,hBC,hBD]
  congr 1
  field_simp [abs_ne_zero.mpr hA₁,abs_ne_zero.mpr hB₀,abs_ne_zero.mpr hC₀,abs_ne_zero.mpr hD₀]

private theorem upper_ideal_frame_finite_coordinate (Q : SL(2, ℝ)) (h : Q 1 0 = 0)
    (x : ℝ) : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) =
      finiteKleinIdeal ((Q 0 1 + x * Q 0 0) / Q 1 1) := by
  let L : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hL₀ : L 1 0 = 1 := rfl
  have hL₁ : L 1 1 = -x := rfl
  have hL : originKleinPole L = finiteKleinIdeal x := by
    rw [originPole_eq_finiteKleinIdeal L (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  have hDet := Q.det_coe
  rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hDet
  let M := L * Q⁻¹
  have hM₀ : M 1 0 = Q 1 1 := by
    simp [M,L,h,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  have hM₁ : M 1 1 = -(Q 0 1 + x*Q 0 0) := by
    simp [M,L,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [←hL,←originKleinPole_precompose,
    originPole_eq_finiteKleinIdeal M (by rw [hM₀]; exact right_ne_zero_of_mul_eq_one hDet),
    hM₀,hM₁,neg_div,neg_neg]

/-- A physical SL frame fixing the three reference ideal points is exactly
one of the two lifts of the identity. -/
theorem actual_origin_ideal_reference_frame_rigidity (Q : SL(2, ℝ)) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    K Complex.I = Complex.I → K (finiteKleinIdeal 0) = finiteKleinIdeal 0 →
    K (finiteKleinIdeal 1) = finiteKleinIdeal 1 → Q = 1 ∨ Q = -1 := by
  intro K hI h₀ h₁
  have hPole : originKleinPole Q⁻¹ = Complex.I := by
    rw [originKleinPole_eq_actual_ideal_point,inv_inv]
    exact hI
  have hc₀ := origin_pole_lower_left_zero_of_eq_I Q⁻¹ hPole
  have hc : Q 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl] at hc₀
    simpa using hc₀
  have hDet := Q.det_coe
  rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hDet
  have hd : Q 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hDet
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal 0) = _ at h₀
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal 1) = _ at h₁
  rw [upper_ideal_frame_finite_coordinate Q hc] at h₀ h₁
  have hB := congrArg (fun u : ℂ => u.re / (1-u.im)) h₀
  rw [finite_ideal_real_coordinate,finite_ideal_real_coordinate,zero_mul,add_zero] at hB
  have hB₀ : Q 0 1 = 0 := (div_eq_zero_iff.mp hB).resolve_right hd
  have hDiag := congrArg (fun u : ℂ => u.re / (1-u.im)) h₁
  rw [finite_ideal_real_coordinate,finite_ideal_real_coordinate,hB₀,one_mul,zero_add] at hDiag
  have hEqu : Q 0 0 = Q 1 1 := (div_eq_iff hd).mp hDiag |>.trans (one_mul _)
  rw [←hEqu] at hDet
  have hN : (Q 0 0 - 1) * (Q 0 0 + 1) = 0 := by nlinarith only [hDet]
  rcases mul_eq_zero.mp hN with ht | ht
  · have ht' : Q 0 0 = 1 := by linarith only [ht]
    left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht',hB₀,hc,←hEqu]
  · have ht' : Q 0 0 = -1 := by linarith only [ht]
    right
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht',hB₀,hc,←hEqu]

/-- Two true frames carrying the same cyclic ideal triple agree up to the
unique ambiguity in an SL representative of an oriented physical frame. -/
theorem actual_origin_ideal_three_point_frame_unique (Q R : SL(2, ℝ)) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let J := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R)
    K Complex.I = J Complex.I → K (finiteKleinIdeal 0) = J (finiteKleinIdeal 0) →
    K (finiteKleinIdeal 1) = J (finiteKleinIdeal 1) → R = Q ∨ R = -Q := by
  intro K J hI h₀ h₁
  let F := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hFix (z : ℂ) (hz : ‖z‖ ≤ 1) (hZ : K z = J z) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q⁻¹ * R)) z = z := by
    rw [slKleinAction_mul_closed _ _ (by simpa using hz)]
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹) (J z) = z
    rw [←hZ,map_inv]
    exact kleinAction_inv_closedDisk F (by simpa using hz)
  rcases actual_origin_ideal_reference_frame_rigidity (Q⁻¹ * R)
    (hFix Complex.I (by simp) hI) (hFix (finiteKleinIdeal 0) (finiteKleinIdeal_norm _).le h₀)
    (hFix (finiteKleinIdeal 1) (finiteKleinIdeal_norm _).le h₁) with h | h
  · exact Or.inl ((inv_mul_eq_iff_eq_mul.mp h).trans (mul_one _))
  · exact Or.inr ((inv_mul_eq_iff_eq_mul.mp h).trans (by simp))

/-- The fixed actual reorientation rotating infinity, zero and one. -/
def actualOriginIdealCyclicTurn : SL(2, ℝ) :=
  ⟨!![0,1;-1,1],by norm_num [Matrix.det_fin_two]⟩

/-- Rotating a physical frame by one position needs exactly this constant
SL matrix, independent of every edge shear. -/
theorem actual_origin_ideal_cyclic_turn_vertices :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ actualOriginIdealCyclicTurn)
    K Complex.I = finiteKleinIdeal 0 ∧ K (finiteKleinIdeal 0) = finiteKleinIdeal 1 ∧
      K (finiteKleinIdeal 1) = Complex.I := by
  intro K
  let R := actualOriginIdealCyclicTurn
  let L (x : ℝ) : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hPole (x : ℝ) : originKleinPole (L x) = finiteKleinIdeal x := by
    have hL₀ : L x 1 0 = 1 := rfl
    have hL₁ : L x 1 1 = -x := rfl
    rw [originPole_eq_finiteKleinIdeal (L x) (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  have hRI₀ : R⁻¹ 1 0 = 1 := by
    norm_num [R,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hRI₁ : R⁻¹ 1 1 = 0 := by
    norm_num [R,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hR₀ : (L 0 * R⁻¹) 1 0 = 1 := by
    norm_num [R,L,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  have hR₁ : (L 0 * R⁻¹) 1 1 = -1 := by
    norm_num [R,L,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  have hR₂ : (L 1 * R⁻¹) 1 0 = 0 := by
    norm_num [R,L,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨?_,?_,?_⟩
  · rw [←(show originKleinPole R⁻¹ = K Complex.I by
      rw [originKleinPole_eq_actual_ideal_point,inv_inv]),
      originPole_eq_finiteKleinIdeal _ (by norm_num [hRI₀]),hRI₀,hRI₁,zero_div,neg_zero]
  · change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R) (finiteKleinIdeal 0) = _
    rw [←hPole,←originKleinPole_precompose,originPole_eq_finiteKleinIdeal _ (by norm_num [hR₀]),
      hR₀,hR₁,div_one,neg_neg]
  · change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R) (finiteKleinIdeal 1) = _
    rw [←hPole,←originKleinPole_precompose,origin_pole_eq_I_of_lower_left_zero _ hR₂]

end WP.V5.Brownian.BC
