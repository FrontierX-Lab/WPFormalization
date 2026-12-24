import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafTraceMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAxialTrace
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Replacing the first trace with its physical length identifies the
measured Jacobian with the absolute crossing-trace speed. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)

private def bcLengthTraceChange (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.arcosh ((z.1 - 2) / 2), z.2)

private def bcLengthTraceScale (z : ℝ × ℝ) : ℝ :=
  (Real.sinh ((bcLengthTraceChange z).1 / 2))⁻¹

private def bcLengthTraceChangeDerivative (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (bcLengthTraceScale z • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The first shifted trace stays on the positive physical length branch. -/
theorem bc_two_leaf_trace_pair_first_gt_four (p : ℝ × ℝ) :
    4 < (bcTwoLeafTracePair p).1 := by
  have hx := Real.exp_pos p.1
  have hy := Real.exp_pos p.2
  unfold bcTwoLeafTracePair
  apply (lt_div_iff₀ (mul_pos hx hy)).mpr
  nlinarith only [sq_nonneg (Real.exp p.1 - Real.exp p.2), hx, hy]

private theorem bc_length_trace_change_injOn :
    InjOn bcLengthTraceChange {p | 4 < p.1} := by
  intro p hp q hq he
  have h₁ := congrArg Prod.fst he
  change 2 * Real.arcosh ((p.1 - 2) / 2) = 2 * Real.arcosh ((q.1 - 2) / 2) at h₁
  have h₁' : Real.arcosh ((p.1 - 2) / 2) = Real.arcosh ((q.1 - 2) / 2) := by linarith
  change 4 < p.1 at hp
  change 4 < q.1 at hq
  have hrec := Real.arcosh_injOn (show (p.1 - 2) / 2 ∈ Ici 1 from by
    apply mem_Ici.mpr; linarith) (show (q.1 - 2) / 2 ∈ Ici 1 from by
    apply mem_Ici.mpr; linarith) h₁'
  have h₂ := congrArg Prod.snd he
  change p.2 = q.2 at h₂
  exact Prod.ext (by linarith) h₂

private theorem bc_length_trace_scale_pos (z : ℝ × ℝ) (hz : 4 < z.1) :
    0 < bcLengthTraceScale z := by
  apply inv_pos.mpr
  apply Real.sinh_pos_iff.mpr
  change 0 < 2 * Real.arcosh ((z.1 - 2) / 2) / 2
  have h := Real.arcosh_pos (show 1 < (z.1 - 2) / 2 by linarith)
  linarith

private theorem bc_length_trace_change_hasFDerivAt (z : ℝ × ℝ) (hz : 4 < z.1) :
    HasFDerivAt bcLengthTraceChange (bcLengthTraceChangeDerivative z) z := by
  have h : 1 < (z.1 - 2) / 2 := by linarith
  have hL := (((Real.hasDerivAt_arcosh (mem_Ioi.mpr h)).comp z.1
    ((((hasDerivAt_id z.1).sub_const 2).div_const 2))).const_mul 2)
  have hL' : HasDerivAt (fun x : ℝ => 2 * Real.arcosh ((x - 2) / 2))
      (bcLengthTraceScale z) z.1 := by
    convert hL using 1
    · rfl
    · unfold bcLengthTraceScale
      rw [show (bcLengthTraceChange z).1 / 2 = Real.arcosh ((z.1 - 2) / 2) by
        unfold bcLengthTraceChange; ring, Real.sinh_arcosh h.le]
      ring
  exact (hL'.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private theorem bc_length_trace_change_derivative_det (z : ℝ × ℝ) :
    LinearMap.det (bcLengthTraceChangeDerivative z).toLinearMap = bcLengthTraceScale z := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, bcLengthTraceChangeDerivative]

/-- The actual child-product length and the shifted crossing trace in the
original strict two-angle cell. -/
def bcTwoLeafLengthCrossingTrace (p : ℝ × ℝ) : ℝ × ℝ :=
  bcLengthTraceChange (bcTwoLeafTracePair (bcAngleLogLambdaRatios p))

/-- Absolute crossing trace speed for the original physical axial motion. -/
def bcTwoLeafAxialTraceSpeed (p : ℝ × ℝ) : ℝ :=
  LinearMap.det (bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).toLinearMap /
    (2 * Real.sinh ((bcTwoLeafLengthCrossingTrace p).1 / 2))

theorem actual_bc_two_leaf_axial_trace_speed_pos (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) : 0 < bcTwoLeafAxialTraceSpeed p := by
  apply div_pos (actual_bc_two_leaf_shifted_trace_det_pos p hp) (mul_pos zero_lt_two ?_)
  exact inv_pos.mp (bc_length_trace_scale_pos _ (bc_two_leaf_trace_pair_first_gt_four _))

/-- In physical length and shifted crossing trace, the Lebesgue density
of the original two-angle coordinates is twice the axial trace speed. -/
theorem actual_bc_two_leaf_length_crossing_trace_pushforward :
    (((volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell).withDensity
      (fun p => ENNReal.ofReal (2 * bcTwoLeafAxialTraceSpeed p))).map
        bcTwoLeafLengthCrossingTrace =
      volume.restrict (bcTwoLeafLengthCrossingTrace '' actualBCTwoLeafOpenCell) := by
  let Z := bcTwoLeafTracePair ∘ bcAngleLogLambdaRatios
  let L (p : ℝ × ℝ) := (bcLengthTraceChangeDerivative (Z p)).comp
    ((bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).comp
      (bcAngleLogLambdaDerivative p))
  have hS : MeasurableSet actualBCTwoLeafOpenCell :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hD (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
      HasFDerivWithinAt bcTwoLeafLengthCrossingTrace (L p) actualBCTwoLeafOpenCell p :=
    ((bc_length_trace_change_hasFDerivAt (Z p) (bc_two_leaf_trace_pair_first_gt_four _)).comp p
      ((bc_two_leaf_trace_pair_hasFDerivAt _).comp p
        (hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2))).hasFDerivWithinAt
  have hI : InjOn bcTwoLeafLengthCrossingTrace actualBCTwoLeafOpenCell := by
    intro p hp q hq he
    apply actual_bc_angle_log_ratios_injOn hp hq
    apply bc_two_leaf_trace_pair_injOn (actual_bc_two_leaf_log_ratios_branch p hp)
      (actual_bc_two_leaf_log_ratios_branch q hq)
    exact bc_length_trace_change_injOn (bc_two_leaf_trace_pair_first_gt_four _)
      (bc_two_leaf_trace_pair_first_gt_four _) he
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (ℝ × ℝ))
    hS.nullMeasurableSet hD hI
  have hρ : (fun p => ENNReal.ofReal |LinearMap.det (L p).toLinearMap|) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell]
      (fun p => ENNReal.ofReal (2 * bcTwoLeafAxialTraceSpeed p)) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    change ENNReal.ofReal |LinearMap.det
      ((bcLengthTraceChangeDerivative (Z p)).toLinearMap.comp
        ((bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).toLinearMap.comp
          (bcAngleLogLambdaDerivative p).toLinearMap))| = _
    have hScale : 0 < bcLengthTraceScale (Z p) :=
      bc_length_trace_scale_pos _ (bc_two_leaf_trace_pair_first_gt_four _)
    rw [LinearMap.det_comp, LinearMap.det_comp, actual_bc_angle_log_ratio_det p hp, mul_one,
      bc_length_trace_change_derivative_det,
      abs_of_pos (mul_pos hScale (actual_bc_two_leaf_shifted_trace_det_pos p hp))]
    congr 1
    unfold bcLengthTraceScale bcTwoLeafAxialTraceSpeed bcTwoLeafLengthCrossingTrace
    change (Real.sinh ((bcLengthTraceChange (Z p)).1 / 2))⁻¹ * _ =
      2 * (_ / (2 * Real.sinh ((bcLengthTraceChange (Z p)).1 / 2)))
    have hNZ := (inv_pos.mp
      (bc_length_trace_scale_pos (Z p) (bc_two_leaf_trace_pair_first_gt_four _))).ne'
    field_simp [hNZ]
  rwa [withDensity_congr_ae hρ] at h


private theorem bc_two_leaf_actual_exp_ratios (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    0 < x ∧ 0 < y ∧
      Real.exp (bcAngleLogLambdaRatios p).1 = x ∧ Real.exp (bcAngleLogLambdaRatios p).2 = y := by
  intro t v x y
  obtain ⟨h₀,h₁,h₂⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₂]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  refine ⟨hx,hy,?_,?_⟩
  all_goals
    rw [actual_bc_two_leaf_cubic_log_ratios p hp, h₀,Real.log_one]
    simp only [sub_zero]
  · exact Real.exp_log hx
  · exact Real.exp_log hy

/-- The first output is the actual Poincaré displacement, and the
second output has exactly the speed used by the measured Jacobian. -/
theorem actual_bc_two_leaf_length_crossing_trace_physical (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    let B := bcChildFoldSL 2 (-Real.log x)
    let C := bcChildFoldSL 0 (Real.log (x/y))
    let g := foldGenerator D vL * foldGenerator D vR
    let z := bcTwoLeafLengthCrossingTrace p
    z.1 = physicalLength g ∧
      ∃ P : SL(2, ℝ),
        physicalAxisTranslation P z.1 = (D.chart v)⁻¹ * g * D.chart v ∧
        bcAxialCrossingTrace C B P 0 = z.2 ∧
        HasDerivAt (bcAxialCrossingTrace C B P) (-bcTwoLeafAxialTraceSpeed p) 0 := by
  intro t v vL vR x y B C g z
  obtain ⟨hx,hy,hX,hY⟩ := bc_two_leaf_actual_exp_ratios p hp
  have hLen := (actual_bc_two_leaf_child_pair_physicalLength p hp D).1
  have hOut : z.1 = physicalLength g := by
    rw [hLen]
    unfold z bcTwoLeafLengthCrossingTrace bcLengthTraceChange
    dsimp only [bcTwoLeafTracePair]
    rw [hX,hY]
  refine ⟨hOut,?_⟩
  obtain ⟨P,hP,_,hD⟩ := actual_bc_two_leaf_axial_trace_derivative p hp D
  refine ⟨P,hOut.symm ▸ hP,?_,?_⟩
  · have hTr := bc_two_leaf_root_right_pair_trace x y hx hy
    have hZero : diagonal 0 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [diagonal_val]
    have hId : P * diagonal 0 * P⁻¹ = 1 := by rw [hZero,mul_one,mul_inv_cancel]
    change 2 - Matrix.trace (C * (P * diagonal 0 * P⁻¹) *
      B * (P * diagonal 0 * P⁻¹)⁻¹).val = z.2
    rw [hId, mul_one, inv_one, mul_one, hTr]
    change 2 - (2 - (x+y+1)^2/y) =
      (Real.exp (bcAngleLogLambdaRatios p).1 + Real.exp (bcAngleLogLambdaRatios p).2 + 1)^2 /
        Real.exp (bcAngleLogLambdaRatios p).2
    rw [hX,hY]
    ring
  · have hSpeed : -bcTwoLeafAxialTraceSpeed p =
        -(((x+y+1)^2/(x*y)) * ((x+y+1)^2/y) * (1+x-y)/(x+y+1)) /
          (2 * Real.sinh (physicalLength g / 2)) := by
      rw [bcTwoLeafAxialTraceSpeed,bc_two_leaf_trace_pair_derivative_det]
      change -(_ / (2 * Real.sinh (z.1 / 2))) = _
      rw [hOut,neg_div]
      dsimp only [bcTwoLeafTracePair]
      rw [hX,hY]
    rwa [hSpeed]

end WP.V5.Brownian.BC.FiniteForestGeometry
