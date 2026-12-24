import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeDecoration
import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic

/-! An actual hyperbolic cuff cannot have an ideal endpoint at any
corner of the original finite fan. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

private theorem actual_origin_lower_entry_of_fixed_framed_pole (A Q : SL(2, ℝ))
    (h : let K (C : SL(2, ℝ)) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C)
         K A (K Q Complex.I) = K Q Complex.I) : inFrame Q A 1 0 = 0 := by
  let K (C : SL(2, ℝ)) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C)
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hQ := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ Q) hI
  change K A (K Q Complex.I) = K Q Complex.I at h
  apply (kleinAction_I_iff_lower_zero (inFrame Q A)).mp
  change K (Q⁻¹*A*Q) Complex.I = Complex.I
  dsimp only [K] at h ⊢
  rw [slKleinAction_mul_closed (Q⁻¹*A) Q hI,slKleinAction_mul_closed Q⁻¹ A hQ,h,map_inv]
  exact kleinAction_inv_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ Q) hI

/-- A hyperbolic original deck motion fixes no true lift of any of the
original labelled cusps. -/
theorem actual_origin_axial_deck_does_not_fix_labelled_pole
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n)
    (γ : S.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (j : Fin n) (d : S.lift.group) :
    let _Γ := S.lift.group
    let Q := S.atlas.scaling (S.labels j)
    let K (M : SL(2, ℝ)) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M)
    let u := K ((d : SL(2, ℝ))*Q) Complex.I
    K γ u ≠ u := by
  intro Γ Q K u he
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels j)
  let a : Γ := d⁻¹ * γ * d
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels j)
  have ha := actual_origin_lower_entry_of_fixed_framed_pole (γ : SL(2, ℝ))
    ((d : SL(2, ℝ))*Q) he
  have hFrame : inFrame Q (a : SL(2, ℝ)) =
      inFrame ((d : SL(2, ℝ))*Q) (γ : SL(2, ℝ)) := by
    simp only [inFrame,a,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev]
    group
  obtain ⟨m,hm⟩ := upper_in_frame_is_power Γ Q p a hp hP
    (by rw [hFrame]; exact ha)
  have hPow := abs_trace_zpow_of_signed_frame Q (p : SL(2, ℝ)) 1 one_ne_zero hP m
  rw [←Subgroup.coe_zpow,←hm] at hPow
  have hTrace : Matrix.trace (a : SL(2, ℝ)).val = Matrix.trace (γ : SL(2, ℝ)).val := by
    have heq := trace_conjugate (γ : SL(2, ℝ)) ((d : SL(2, ℝ))⁻¹)
    simpa only [a,Subgroup.coe_mul,Subgroup.coe_inv,inv_inv] using heq
  rw [hTrace] at hPow
  exact (not_lt_of_ge hPow.le) hγ

/-- No original lifted ideal triangle corner is an endpoint of any
actual hyperbolic deck axis. -/
theorem actual_origin_axial_deck_does_not_fix_fan_corner
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (γ : S.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (t : ActualOriginLiftedFanCell S i) (k : Fin 3) :
    let u := actualOriginLiftedFanVertex S i t k
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) u ≠ u := by
  intro u he
  obtain ⟨j,d,hPole⟩ := actual_origin_lifted_shape_cusp_row_exists S i t k
  rw [actual_origin_shape_cusp_row_pole,actualOriginLabelledCuspRow,
    originKleinPole_eq_actual_ideal_point,mul_inv_rev,Subgroup.coe_inv,inv_inv,inv_inv] at hPole
  apply actual_origin_axial_deck_does_not_fix_labelled_pole S γ hγ j d
  dsimp only
  rw [hPole]
  exact he

end WP.V5.Brownian.BC
