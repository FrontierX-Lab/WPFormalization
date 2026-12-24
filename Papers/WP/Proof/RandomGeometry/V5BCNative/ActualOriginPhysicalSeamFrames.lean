import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalSeamArguments
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShearTransition
import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer

/-! The relative chart between an incoming triangle and its common
physical seam is the positive-dilation Möbius map forced by the endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- The two exact incoming endpoints force the change of physical frame
on every point of the upper half-plane, with positive real scale. -/
theorem actual_origin_incoming_to_seam_smul (T : SL(2, ℝ))
    (h₀ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (finiteKleinIdeal 0) =
      finiteKleinIdeal 0)
    (h₁ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (finiteKleinIdeal 1) = Complex.I) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℍ, ((T • z : ℍ) : ℂ) = r * ((z : ℂ) / (1 - (z : ℂ))) := by
  let R := actualOriginIdealCyclicTurn
  have hR := actual_origin_ideal_cyclic_turn_vertices
  have hD0 : (R⁻¹ * (T * R)) 1 0 = 0 := by
    apply (kleinAction_I_iff_lower_zero _).mp
    rw [slKleinAction_mul_closed _ _ (by simp),slKleinAction_mul_closed _ _ (by simp),hR.1,h₀]
    rw [←hR.1,map_inv]
    exact kleinAction_inv_closedDisk _ (by simp)
  have hD1 : (T * (R * R)) 1 0 = 0 := by
    apply (kleinAction_I_iff_lower_zero _).mp
    rw [slKleinAction_mul_closed _ _ (by simp),slKleinAction_mul_closed _ _ (by simp),hR.1,
      hR.2.1,h₁]
  have hU : T 0 1 = 0 := by
    simpa [R,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two] using hD0
  have hL : T 1 0 = -T 1 1 := by
    simp [R,actualOriginIdealCyclicTurn,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two] at hD1
    linarith only [hD1]
  have hDet := T.det_coe
  rw [Matrix.det_fin_two,hU,zero_mul,sub_zero] at hDet
  have hn : T 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hDet
  refine ⟨(T 1 1)⁻¹ ^ 2,sq_pos_of_ne_zero (inv_ne_zero hn),?_⟩
  intro z
  have hZ : 1 - (z : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.one_im,Complex.zero_im,zero_sub] at hi
    exact z.im_pos.ne' (neg_eq_zero.mp hi)
  have hT : T 0 0 = (T 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hDet
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((T 0 0 : ℂ) * (z : ℂ) + (T 0 1 : ℂ)) /
    ((T 1 0 : ℂ) * (z : ℂ) + (T 1 1 : ℂ)) = _
  simp only [hT,hU,hL,Complex.ofReal_zero,add_zero,Complex.ofReal_neg,
    Complex.ofReal_inv,Complex.ofReal_pow]
  have hC : (T 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  rw [show (-(T 1 1 : ℂ)) * (z : ℂ) + (T 1 1 : ℂ) =
    (T 1 1 : ℂ) * (1 - (z : ℂ)) by ring]
  field_simp [hC,hZ]

/-- A strict adjacent physical center test derives the BC incoming
condition directly from the literal two matching seam endpoints. -/
theorem actual_origin_child_angles_of_matching_seam_endpoints (A B C T : SL(2, ℝ))
    (z v : ℍ)
    (h₀ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (finiteKleinIdeal 0) =
      finiteKleinIdeal 0)
    (h₁ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (finiteKleinIdeal 1) = Complex.I)
    (hA : A 1 0 = 0) (hB : B 1 1 = 0) (hC : C 1 1 = -C 1 0)
    (hZab : 1 / (A • z).im = 1 / (B • z).im)
    (hWab : 1 / (A • (T • v)).im = 1 / (B • (T • v)).im)
    (hZac : 1 / (A • z).im = 1 / (C • z).im)
    (hWac : 1 / (A • (T • v)).im < 1 / (C • (T • v)).im) :
    Complex.arg (z : ℂ) < (actualOriginCenterAngles v).1 + (actualOriginCenterAngles v).2 := by
  obtain ⟨r,hr,hT⟩ := actual_origin_incoming_to_seam_smul T h₀ h₁
  exact actual_origin_nearest_seam_child_angle_sum A B C z (T • v) v hr (hT v)
    hA hB hC hZab hWab hZac hWac

end WP.V5.Brownian.BC
