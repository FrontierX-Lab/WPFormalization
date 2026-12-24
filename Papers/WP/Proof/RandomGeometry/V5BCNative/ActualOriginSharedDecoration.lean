import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanLocallyFinite
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalLambdaReadout
import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

/-! An actual shared ideal vertex has one physical decoration. The two
row representatives can only differ by the sign of a true cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n)

/-- The literal chosen width-one decoration of an original lifted cusp. -/
def actualOriginLabelledCuspRow (j : Fin n) (g : S.lift.group) : SL(2, ℝ) :=
  (S.atlas.scaling (S.labels j))⁻¹ * ((g⁻¹ : S.lift.group) : SL(2, ℝ))

/-- Equal original lifted cusp poles force the same label and the same
actual lower row up to the SL sign of the stabilizing cusp period. -/
theorem actual_origin_shared_cusp_decoration (j k : Fin n) (g h : S.lift.group)
    (hPole : originKleinPole (actualOriginLabelledCuspRow S j g) =
      originKleinPole (actualOriginLabelledCuspRow S k h)) :
    j = k ∧ ∃ e ∈ ({1,-1} : Set ℝ), ∀ l : Fin 2,
      actualOriginLabelledCuspRow S k h 1 l = e * actualOriginLabelledCuspRow S j g 1 l := by
  let Γ := S.lift.group
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  have hEq : j = k := by
    by_contra hne
    exact (actual_labelled_cusp_klein_poles_ne S j k hne g h) hPole
  refine ⟨hEq,?_⟩
  subst k
  let Q := S.atlas.scaling (S.labels j)
  let f := S.atlas.generator (S.labels j)
  let a : Γ := h⁻¹ * g
  let G := (g : SL(2, ℝ))
  let H := (h : SL(2, ℝ))
  let hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hQ := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ Q) hI
  simp only [actualOriginLabelledCuspRow,originKleinPole_eq_actual_ideal_point,
    mul_inv_rev,Subgroup.coe_inv,inv_inv] at hPole
  have hFix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I := by
    have he := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H⁻¹)) hPole
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H⁻¹)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (G*Q)) Complex.I) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H⁻¹)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (H*Q)) Complex.I) at he
    rw [slKleinAction_mul_closed G Q hI,slKleinAction_mul_closed H Q hI,
      ←slKleinAction_mul_closed H⁻¹ G hQ,←slKleinAction_mul_closed H⁻¹ H hQ,
      inv_mul_cancel,map_one,kleinAction_one_closed hQ] at he
    exact he
  obtain ⟨m,hm⟩ := cusp_boundary_fix_is_power Γ f (atlas_generator_primitive Γ S.atlas (S.labels j))
    Q 1 one_ne_zero (atlas_generator_signed_frame Γ S.atlas (S.labels j)) a hFix
  have hpow : (a : SL(2, ℝ)) = (f : SL(2, ℝ)) ^ m := by rw [hm,Subgroup.coe_zpow]
  have hNormal := signed_inFrame_zpow_in_cusp_frame Q (f : SL(2, ℝ)) 1 one_ne_zero
    (atlas_generator_signed_frame Γ S.atlas (S.labels j)) m
  rw [←hpow,mul_one] at hNormal
  have hRow : actualOriginLabelledCuspRow S j h =
      inFrame Q (a : SL(2, ℝ)) * actualOriginLabelledCuspRow S j g := by
    change Q⁻¹ * H⁻¹ = (Q⁻¹ * (H⁻¹ * G) * Q) * (Q⁻¹ * G⁻¹)
    group
  rcases hNormal with hup | hup
  · refine ⟨1,Or.inl rfl,fun l => ?_⟩
    rw [hRow,hup,one_mul]
    simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  · refine ⟨-1,Or.inr rfl,fun l => ?_⟩
    rw [hRow,hup,neg_mul,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,neg_one_mul]
    congr 1
    simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]

/-- Replacing the actual row at a common ideal corner leaves its physical
edge determinant unchanged. -/
theorem actual_origin_physical_lambda_eq_of_shared_cusp (j k : Fin n) (g h : S.lift.group)
    (hPole : originKleinPole (actualOriginLabelledCuspRow S j g) =
      originKleinPole (actualOriginLabelledCuspRow S k h)) (M : SL(2, ℝ)) :
    actualOriginPhysicalLambda (actualOriginLabelledCuspRow S j g) M =
      actualOriginPhysicalLambda (actualOriginLabelledCuspRow S k h) M := by
  obtain ⟨_,e,he,hRows⟩ := actual_origin_shared_cusp_decoration S j k g h hPole
  unfold actualOriginPhysicalLambda
  rw [hRows 0,hRows 1]
  rcases he with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_mul,one_mul]
    rw [show -((actualOriginLabelledCuspRow S j g) 1 0 * M 1 1) -
      -((actualOriginLabelledCuspRow S j g) 1 1 * M 1 0) =
      -((actualOriginLabelledCuspRow S j g) 1 0 * M 1 1 -
        (actualOriginLabelledCuspRow S j g) 1 1 * M 1 0) by ring,abs_neg]

end WP.V5.Brownian.BC
