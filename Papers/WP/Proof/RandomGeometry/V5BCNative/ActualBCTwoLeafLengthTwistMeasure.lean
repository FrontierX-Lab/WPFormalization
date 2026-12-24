import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafTwistInversion

/-! The original strict two-angle Brownian cell has constant density
one half in its physical length and signed inverse trace coordinates. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private def bcLengthTraceSine (z : ℝ × ℝ) : ℝ :=
  Real.sinh (Real.arcosh ((z.1 - 2) / 2))

private def bcTwistTraceSine (z : ℝ × ℝ) : ℝ :=
  Real.sinh (Real.arcosh (bcTwistTraceArgument z))

private def bcTraceLengthTwistDerivative (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((bcLengthTraceSine z)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-(bcTwistTraceSine z)⁻¹ •
      (bcTwistTraceScale z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (z.2 * (2 / z.1^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ))

private theorem bc_twist_trace_scale_hasDerivAt (X : ℝ) (hX : X ≠ 0) :
    HasDerivAt bcTwistTraceScale (2 / X^2) X := by
  have h := ((hasDerivAt_inv hX).const_mul 2).const_sub (1/2)
  have he : bcTwistTraceScale =ᶠ[nhds X] (fun Y => (1/2 : ℝ) - 2 * Y⁻¹) := by
    filter_upwards [eventually_ne_nhds hX] with Y hY
    unfold bcTwistTraceScale
    field_simp [hY]
    ring
  have h' : HasDerivAt (fun Y => (1/2 : ℝ) - 2 * Y⁻¹) (2 / X^2) X := by
    convert h using 1
    ring
  exact h'.congr_of_eventuallyEq he

private theorem bc_trace_length_twist_hasFDerivAt (z : ℝ × ℝ)
    (hX : 4 < z.1) (hB : 1 < bcTwistTraceArgument z) :
    HasFDerivAt bcTraceLengthTwist (bcTraceLengthTwistDerivative z) z := by
  have hA : 1 < (z.1 - 2) / 2 := by linarith
  have hL := (((Real.hasDerivAt_arcosh (mem_Ioi.mpr hA)).comp z.1
    ((((hasDerivAt_id z.1).sub_const 2).div_const 2))).const_mul 2)
  have hL' : HasDerivAt (fun X : ℝ => 2 * Real.arcosh ((X - 2) / 2))
      (bcLengthTraceSine z)⁻¹ z.1 := by
    convert hL using 1
    · rfl
    · rw [bcLengthTraceSine,Real.sinh_arcosh hA.le]
      ring
  have hK := (bc_twist_trace_scale_hasDerivAt z.1 (by linarith)).comp_hasFDerivAt z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hB' := (hK.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub_const 1
  change HasFDerivAt bcTwistTraceArgument
    (bcTwistTraceScale z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
      z.2 • ((2 / z.1^2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z at hB'
  have hB'' : HasFDerivAt bcTwistTraceArgument
      (bcTwistTraceScale z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (z.2 * (2 / z.1^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    rwa [smul_smul] at hB'
  have hτ : HasDerivAt (-(Real.arcosh : ℝ → ℝ)) (-(bcTwistTraceSine z)⁻¹)
      (bcTwistTraceArgument z) := by
    rw [bcTwistTraceSine,Real.sinh_arcosh hB.le]
    exact (Real.hasDerivAt_arcosh (mem_Ioi.mpr hB)).neg
  exact (hL'.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
    (hτ.comp_hasFDerivAt z hB'')

private theorem bc_trace_length_twist_derivative_det (z : ℝ × ℝ) :
    LinearMap.det (bcTraceLengthTwistDerivative z).toLinearMap =
      -(bcTwistTraceScale z.1 / (bcLengthTraceSine z * bcTwistTraceSine z)) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, bcTraceLengthTwistDerivative,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem bc_trace_length_twist_injOn :
    InjOn bcTraceLengthTwist {z | 4 < z.1 ∧ 1 < bcTwistTraceArgument z} := by
  intro p hp q hq he
  have h₁ := congrArg Prod.fst he
  change 2 * Real.arcosh ((p.1 - 2) / 2) = 2 * Real.arcosh ((q.1 - 2) / 2) at h₁
  have h₁' : Real.arcosh ((p.1 - 2) / 2) = Real.arcosh ((q.1 - 2) / 2) := by linarith
  have hp₀ : 4 < p.1 := hp.1
  have hq₀ : 4 < q.1 := hq.1
  have hA := Real.arcosh_injOn
    (show (p.1 - 2) / 2 ∈ Ici 1 by apply mem_Ici.mpr; linarith)
    (show (q.1 - 2) / 2 ∈ Ici 1 by apply mem_Ici.mpr; linarith) h₁'
  have hX : p.1 = q.1 := by linarith
  have h₂ := congrArg Prod.snd he
  change -Real.arcosh (bcTwistTraceArgument p) = -Real.arcosh (bcTwistTraceArgument q) at h₂
  have hB := Real.arcosh_injOn (mem_Ici.mpr hp.2.le) (mem_Ici.mpr hq.2.le) (neg_inj.mp h₂)
  unfold bcTwistTraceArgument at hB
  rw [←hX] at hB
  have hk : bcTwistTraceScale p.1 ≠ 0 :=
    (div_pos (sub_pos.mpr hp₀) (mul_pos zero_lt_two (by linarith))).ne'
  exact Prod.ext hX (mul_left_cancel₀ hk (sub_left_inj.mp hB))

private def bcTwoLeafLengthTwistDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (bcTraceLengthTwistDerivative (bcTwoLeafTracePair (bcAngleLogLambdaRatios p))).comp
    ((bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).comp (bcAngleLogLambdaDerivative p))

private theorem bc_two_leaf_length_twist_hasFDerivAt (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) :
    HasFDerivAt bcTwoLeafLengthTwist (bcTwoLeafLengthTwistDerivative p) p :=
  (bc_trace_length_twist_hasFDerivAt _ (bc_two_leaf_trace_pair_first_gt_four _)
    (actual_bc_two_leaf_twist_argument_gt_one p hp)).comp p
    ((bc_two_leaf_trace_pair_hasFDerivAt _).comp p
      (hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2))

private theorem bc_two_leaf_length_twist_injOn :
    InjOn bcTwoLeafLengthTwist actualBCTwoLeafOpenCell := by
  intro p hp q hq he
  apply actual_bc_angle_log_ratios_injOn hp hq
  apply bc_two_leaf_trace_pair_injOn (actual_bc_two_leaf_log_ratios_branch p hp)
    (actual_bc_two_leaf_log_ratios_branch q hq)
  exact bc_trace_length_twist_injOn
    ⟨bc_two_leaf_trace_pair_first_gt_four _,actual_bc_two_leaf_twist_argument_gt_one p hp⟩
    ⟨bc_two_leaf_trace_pair_first_gt_four _,actual_bc_two_leaf_twist_argument_gt_one q hq⟩ he

private theorem bc_two_leaf_length_twist_derivative_det (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) :
    LinearMap.det (bcTwoLeafLengthTwistDerivative p).toLinearMap = -2 := by
  let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios p)
  let J := LinearMap.det (bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).toLinearMap
  let H := bcLengthTraceSine z
  let K := bcTwistTraceSine z
  let k := bcTwistTraceScale z.1
  have hX : 4 < z.1 := bc_two_leaf_trace_pair_first_gt_four _
  have hk : 0 < k := div_pos (sub_pos.mpr hX) (mul_pos zero_lt_two (by linarith))
  have hH : 0 < H := Real.sinh_pos_iff.mpr (Real.arcosh_pos (by linarith))
  have hK : 0 < K := Real.sinh_pos_iff.mpr
    (Real.arcosh_pos (actual_bc_two_leaf_twist_argument_gt_one p hp))
  have hHalve : (bcTwoLeafLengthCrossingTrace p).1 / 2 = Real.arcosh ((z.1-2)/2) := by
    change (2 * Real.arcosh ((z.1-2)/2)) / 2 = _
    ring
  have hS := actual_bc_two_leaf_twist_trace_speed_normalization p hp
  change K = k * bcTwoLeafAxialTraceSpeed p at hS
  rw [bcTwoLeafAxialTraceSpeed,hHalve] at hS
  change K = k * (J / (2*H)) at hS
  unfold bcTwoLeafLengthTwistDerivative
  rw [ContinuousLinearMap.toLinearMap_comp,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp,LinearMap.det_comp,actual_bc_angle_log_ratio_det p hp,mul_one,
    bc_trace_length_twist_derivative_det]
  change -(k / (H*K)) * J = -2
  have hS' := (eq_div_iff (mul_pos zero_lt_two hH).ne').mp (by
    simpa only [mul_div_assoc] using hS : K = k*J/(2*H))
  field_simp [hH.ne',hK.ne']
  linear_combination hS'

/-- The original two-angle Lebesgue measure pushes to exactly one half
of Lebesgue measure on the length and signed inverse trace image. -/
theorem actual_bc_two_leaf_length_twist_pushforward :
    ((volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell).map bcTwoLeafLengthTwist =
      ((2 : ℝ≥0∞)⁻¹) • volume.restrict (bcTwoLeafLengthTwist '' actualBCTwoLeafOpenCell) := by
  have hS : MeasurableSet actualBCTwoLeafOpenCell :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hD (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
      HasFDerivWithinAt bcTwoLeafLengthTwist (bcTwoLeafLengthTwistDerivative p)
        actualBCTwoLeafOpenCell p :=
    (bc_two_leaf_length_twist_hasFDerivAt p hp).hasFDerivWithinAt
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (ℝ × ℝ))
    hS.nullMeasurableSet hD bc_two_leaf_length_twist_injOn
  have hρ : (fun p => ENNReal.ofReal |LinearMap.det (bcTwoLeafLengthTwistDerivative p).toLinearMap|)
      =ᵐ[(volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell] (fun _ => (2 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    rw [bc_two_leaf_length_twist_derivative_det p hp]
    norm_num
  have hm : AEMeasurable bcTwoLeafLengthTwist (volume.restrict actualBCTwoLeafOpenCell) :=
    (show ContinuousOn bcTwoLeafLengthTwist actualBCTwoLeafOpenCell from
      fun p hp => (hD p hp).continuousWithinAt).aemeasurable hS
  rw [withDensity_congr_ae hρ,withDensity_const,Measure.map_smul _ hm] at h
  rw [←h,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

end WP.V5.Brownian.BC.FiniteForestGeometry
