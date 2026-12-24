import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPeriodEndpointJets
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! The actual parabolic determines the differentiable cusp-row readouts.
They do not depend on differentiating a chosen normalization frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology
open Filter
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

namespace WP.V5.Brownian.BC

/-- The marked parabolic's two entries recover the actual finite pole and
absolute lower-row log scale in a fixed physical axial frame. -/
theorem actual_origin_fn_cusp_row_readouts_of_parabolic_lift
    (A M : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0) (hM : M 1 0 ≠ 0)
    (hNorm : A = M⁻¹ * unipotent q * M) :
    actualOriginCuspRowPosition M = (A 0 0 - 1) / A 1 0 ∧
      actualOriginCuspRowLogScale M = (Real.log |A 1 0| - Real.log |q|) / 2 := by
  have hDet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    (Matrix.det_fin_two M.val).symm.trans M.det_coe
  have h00 : A 0 0 = 1 + q * M 1 1 * M 1 0 := by
    rw [hNorm]
    simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination hDet
  have h10 : A 1 0 = -q * (M 1 0) ^ 2 := by
    rw [hNorm]
    simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.mul_apply,Fin.sum_univ_two]
    ring
  constructor
  · rw [actualOriginCuspRowPosition,h00,h10]
    field_simp [hq,hM]
    ring
  · rw [actualOriginCuspRowLogScale,h10,abs_mul,abs_neg,abs_pow,
      Real.log_mul (abs_ne_zero.mpr hq) (pow_ne_zero 2 (abs_ne_zero.mpr hM)),Real.log_pow]
    ring

/-- For the varying marked parabolic in the actual cuff frame, the
position and scale jets follow directly from its two smooth entries. -/
theorem actual_origin_fn_cusp_jets_of_parabolic_curve
    (A M : ℝ → SL(2, ℝ)) (q da dc : ℝ) (hq : q ≠ 0)
    (hM : ∀ᶠ t in 𝓝 0, M t 1 0 ≠ 0) (hA : A 0 1 0 ≠ 0)
    (hNorm : ∀ᶠ t in 𝓝 0, A t = (M t)⁻¹ * unipotent q * M t)
    (ha : HasDerivAt (fun t => A t 0 0) da 0)
    (hc : HasDerivAt (fun t => A t 1 0) dc 0) :
    HasDerivAt (fun t => actualOriginCuspRowPosition (M t))
      ((da * A 0 1 0 - (A 0 0 0 - 1) * dc) / (A 0 1 0) ^ 2) 0 ∧
    HasDerivAt (fun t => actualOriginCuspRowLogScale (M t)) (dc / A 0 1 0 / 2) 0 := by
  have hEq : ∀ᶠ t in 𝓝 0,
      actualOriginCuspRowPosition (M t) = (A t 0 0 - 1) / A t 1 0 ∧
      actualOriginCuspRowLogScale (M t) = (Real.log |A t 1 0| - Real.log |q|) / 2 := by
    filter_upwards [hM,hNorm] with t hm hn
    exact actual_origin_fn_cusp_row_readouts_of_parabolic_lift (A t) (M t) q hq hm hn
  have hPos : HasDerivAt (fun t => (A t 0 0 - 1) / A t 1 0)
      ((da * A 0 1 0 - (A 0 0 0 - 1) * dc) / (A 0 1 0) ^ 2) 0 :=
    (ha.sub_const 1).div hc hA
  let c (t : ℝ) : ℝ := A t 1 0
  have hDeriv : HasDerivAt c dc 0 := hc
  have hLog : HasDerivAt (fun t => Real.log (A t 1 0)) (dc / A 0 1 0) 0 := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_log (x := c 0) hA).comp 0 hDeriv
  have hScale : HasDerivAt (fun t => (Real.log |A t 1 0| - Real.log |q|) / 2)
      (dc / A 0 1 0 / 2) 0 := by
    simpa only [Real.log_abs] using (hLog.sub_const (Real.log |q|)).div_const 2
  exact ⟨hPos.congr_of_eventuallyEq (hEq.mono fun _ h => h.1),
    hScale.congr_of_eventuallyEq (hEq.mono fun _ h => h.2)⟩

/-- The genuine normalized parabolic has a unique trace-two lift.
The same projective normalization rules out the negative matrix lift. -/
theorem actual_origin_parabolic_trace_two_lift_eq
    (A M : SL(2, ℝ)) (q : ℝ) (hTrace : Matrix.trace A.val = 2)
    (hNorm : project M * project A * (project M)⁻¹ = project (unipotent q)) :
    A = M⁻¹ * unipotent q * M := by
  have hProject : project A = project (M⁻¹ * unipotent q * M) := by
    simp only [project.map_mul,project.map_inv]
    rw [←hNorm]
    group
  rcases sl_mk_eq_sign _ _ hProject with h | h
  · exact h
  · have hU : Matrix.trace ((M⁻¹ * unipotent q * M).val) = 2 := by
      rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_comm,
        Matrix.SpecialLinearGroup.coe_mul,←Matrix.mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul]
      norm_num [unipotent,Matrix.trace_fin_two]
    rw [h,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,hU] at hTrace
    norm_num at hTrace

/-- The actual cusp jets for a projective parabolic variation depend only
on its smoothly varying trace-two lift in the physical axial frame. -/
theorem actual_origin_fn_cusp_jets_of_projective_parabolic_curve
    (A M : ℝ → SL(2, ℝ)) (q da dc : ℝ) (hq : q ≠ 0)
    (hM : ∀ᶠ t in 𝓝 0, M t 1 0 ≠ 0) (hA : A 0 1 0 ≠ 0)
    (hTrace : ∀ᶠ t in 𝓝 0, Matrix.trace (A t).val = 2)
    (hNorm : ∀ᶠ t in 𝓝 0,
      project (M t) * project (A t) * (project (M t))⁻¹ = project (unipotent q))
    (ha : HasDerivAt (fun t => A t 0 0) da 0)
    (hc : HasDerivAt (fun t => A t 1 0) dc 0) :
    HasDerivAt (fun t => actualOriginCuspRowPosition (M t))
      ((da * A 0 1 0 - (A 0 0 0 - 1) * dc) / (A 0 1 0) ^ 2) 0 ∧
    HasDerivAt (fun t => actualOriginCuspRowLogScale (M t)) (dc / A 0 1 0 / 2) 0 := by
  apply actual_origin_fn_cusp_jets_of_parabolic_curve A M q da dc hq hM hA _ ha hc
  filter_upwards [hTrace,hNorm] with t ht hp
  exact actual_origin_parabolic_trace_two_lift_eq (A t) (M t) q ht hp

end WP.V5.Brownian.BC
