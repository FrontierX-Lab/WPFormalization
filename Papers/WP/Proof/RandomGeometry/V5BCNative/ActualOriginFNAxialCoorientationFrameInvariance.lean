import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPeriodicCoorientation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNContactContraction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.Geometry.HyperbolicNormalizer

/-! A positive hyperbolic axis has one signed physical crossing rate,
independently of either normalized axial frame used for its cuff lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.Geometry.HyperbolicThin (offDiagonal_zero_of_commute_diagonal)

namespace WP.V5.Brownian.BC

/-- Two normalized positive axial frames act on all finite pole
coordinates by a common positive dilation. -/
theorem actual_origin_fn_positive_axial_frames_pole_dilation
    (Q R : SL(2, ℝ)) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : project (Q * diagonal ℓ * Q⁻¹) = project (R * diagonal ℓ * R⁻¹)) :
    ∃ r : ℝ, 0 < r ∧ ∀ M : SL(2, ℝ),
      ((M * Q) 1 0 ≠ 0 ↔ (M * R) 1 0 ≠ 0) ∧
      actualOriginCuspRowPosition (M * R) = r * actualOriginCuspRowPosition (M * Q) := by
  let A := diagonal ℓ
  let B := Q⁻¹ * R
  have hP : project A = project (B*A*B⁻¹) := by
    have he := congrArg (fun U => (project Q)⁻¹ * U * project Q) h
    simp only [A,B,map_mul,map_inv] at he ⊢
    calc
      _ = (project Q)⁻¹ * (project Q * project (diagonal ℓ) * (project Q)⁻¹) * project Q := by
        group
      _ = (project Q)⁻¹ * (project R * project (diagonal ℓ) * (project R)⁻¹) * project Q := he
      _ = _ := by group
  have hCom : Commute A B := by
    have hForm : B*A*B⁻¹ = A := by
      rcases sl2_eq_or_eq_neg_of_projective_eq A (B*A*B⁻¹) hP with he | he
      · exact he
      · have hTr := trace_conjugate A B
        rw [he,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg] at hTr
        have hPos : 0 < Matrix.trace A.val := by
          rw [show A = diagonal ℓ from rfl,trace_diagonal]
          positivity
        exfalso
        linarith only [hTr,hPos]
    change A*B=B*A
    calc
      A*B = (B*A*B⁻¹)*B := congrArg (· * B) hForm.symm
      _ = B*A := by group
  have hOff₀ : A 0 1 = 0 := by simp [A,diagonal_val]
  have hOff₁ : A 1 0 = 0 := by simp [A,diagonal_val]
  have hDiff : A 0 0 ≠ A 1 1 := by
    have hp : Real.exp (-ℓ/2) < Real.exp (ℓ/2) := Real.exp_lt_exp.mpr (by linarith)
    simpa [A,diagonal_val,Real.exp_neg,neg_div] using hp.ne.symm
  obtain ⟨h01,h10⟩ := offDiagonal_zero_of_commute_diagonal A B hOff₀ hOff₁ hDiff hCom
  have hDet := B.det_coe
  rw [Matrix.det_fin_two,h01,zero_mul,sub_zero] at hDet
  have hB00 : B 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hDet
  have hB11 : B 1 1 = (B 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hDet
  let r := (B 0 0)⁻¹ ^ 2
  have hR : 0 < r := by
    change 0 < (B 0 0)⁻¹ ^ 2
    exact sq_pos_of_ne_zero (inv_ne_zero hB00)
  refine ⟨r,hR,fun M => ?_⟩
  have hE : M*R = (M*Q)*B := by dsimp only [B]; group
  have hE₀ : (M*R) 1 0 = (M*Q) 1 0 * B 0 0 := by
    rw [hE]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,h10,
      mul_zero,add_zero]
  have hE₁ : (M*R) 1 1 = (M*Q) 1 1 * B 1 1 := by
    rw [hE]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,h01,
      mul_zero,zero_add]
  refine ⟨?_,?_⟩
  · rw [hE₀]
    exact ⟨fun h => mul_ne_zero h hB00,fun h hz => h (by rw [hz,zero_mul])⟩
  · unfold actualOriginCuspRowPosition
    rw [hE₁,hE₀,hB11]
    by_cases hM : (M*Q) 1 0 = 0
    · rw [hM,zero_mul,div_zero,div_zero,neg_zero,mul_zero]
    · change -((M*Q) 1 1 * (B 0 0)⁻¹ / ((M*Q) 1 0 * B 0 0)) =
        ((B 0 0)⁻¹)^2 * (-((M*Q) 1 1 / (M*Q) 1 0))
      field_simp [hM,hB00]

/-- The physical signed crossing rate is exactly independent of the
particular positive normalization of the same marked axial word. -/
theorem actual_origin_fn_cooriented_crossing_rate_frame_invariant
    (Q R M N : SL(2, ℝ)) (ℓ ε : ℝ) (hℓ : 0 < ℓ)
    (h : project (Q * diagonal ℓ * Q⁻¹) = project (R * diagonal ℓ * R⁻¹)) :
    actualOriginCoorientedCrossingRate ε (actualOriginCuspRowPosition (M * R))
      (actualOriginCuspRowPosition (N * R)) =
    actualOriginCoorientedCrossingRate ε (actualOriginCuspRowPosition (M * Q))
      (actualOriginCuspRowPosition (N * Q)) := by
  obtain ⟨r,hr,hD⟩ := actual_origin_fn_positive_axial_frames_pole_dilation Q R ℓ hℓ h
  rw [(hD M).2,(hD N).2]
  let x := actualOriginCuspRowPosition (M*Q)
  let y := actualOriginCuspRowPosition (N*Q)
  have hSign : (r*x)*(r*y) < 0 ↔ x*y < 0 := by
    rw [show (r*x)*(r*y) = r^2*(x*y) by ring]
    have he : r^2*(x*y) < r^2*0 ↔ x*y < 0 := mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hr)
    simpa only [mul_zero] using he
  change actualOriginCoorientedCrossingRate ε (r*x) (r*y) =
    actualOriginCoorientedCrossingRate ε x y
  simp only [actualOriginCoorientedCrossingRate,hSign]
  split
  · rename_i hCross
    congr 1
    have hMono : Monotone (fun t : ℝ => r*t) := fun _ _ h => mul_le_mul_of_nonneg_left h hr.le
    have hMin : min (r*x) (r*y) = r*min x y := hMono.map_min.symm
    have hMax : max (r*x) (r*y) = r*max x y := hMono.map_max.symm
    rw [hMin,hMax,actualOriginCrossingTwistRate,actualOriginCrossingTwistRate,
      ←mul_add,←mul_sub,show 2*(r*(min x y-max x y)) = r*(2*(min x y-max x y)) by ring,
      mul_div_mul_left _ _ hr.ne']
  · rfl

end WP.V5.Brownian.BC
