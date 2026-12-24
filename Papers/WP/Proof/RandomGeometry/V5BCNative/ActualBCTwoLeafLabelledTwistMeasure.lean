import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafLengthTwistMeasure

/-! The frozen labelled BC coefficient exactly cancels the measured
Jacobian factor on the original two-leaf geometry. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry

theorem measurable_bc_two_leaf_length_twist : Measurable bcTwoLeafLengthTwist := by
  have hLog : Measurable Real.log := Real.measurable_log
  have hAcosh : Measurable Real.arcosh := by
    unfold Real.arcosh
    exact hLog.comp (measurable_id.add
      (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const _).sub measurable_const)))
  have hAngles : Measurable bcAngleLogLambdaRatios := by
    unfold bcAngleLogLambdaRatios
    let hs := Real.continuous_sin.measurable
    let hS := hLog.comp (hs.comp (measurable_fst.add measurable_snd))
    exact ((hLog.comp (hs.comp measurable_fst)).sub hS).prodMk
      ((hLog.comp (hs.comp measurable_snd)).sub hS)
  have hTrace : Measurable bcTwoLeafTracePair := by
    unfold bcTwoLeafTracePair
    have hx : Measurable (fun p : ℝ × ℝ => Real.exp p.1) :=
      Real.continuous_exp.measurable.comp measurable_fst
    have hy : Measurable (fun p : ℝ × ℝ => Real.exp p.2) :=
      Real.continuous_exp.measurable.comp measurable_snd
    have hs : Measurable (fun p : ℝ × ℝ => (Real.exp p.1 + Real.exp p.2 + 1)^2) :=
      ((hx.add hy).add measurable_const).pow_const 2
    exact (hs.div (hx.mul hy)).prodMk (hs.div hy)
  have hTwist : Measurable bcTraceLengthTwist := by
    unfold bcTraceLengthTwist bcTwistTraceArgument bcTwistTraceScale
    refine Measurable.prodMk
      (measurable_const.mul (hAcosh.comp ((measurable_fst.sub measurable_const).div_const 2))) ?_
    exact (hAcosh.comp
        ((((measurable_fst.sub measurable_const).div (measurable_const.mul measurable_fst)).mul
          measurable_snd).sub measurable_const)).neg
  exact hTwist.comp (hTrace.comp hAngles)

/-- The original two-leaf length and inverse trace readout on the
labelled finite tree space. The other shapes have zero size-two mass. -/
def actualBCTwoLeafLabelledLengthTwist
    (q : FiniteTree × Equiv.Perm (Fin 2)) : (ℝ × ℝ) × Equiv.Perm (Fin 2) :=
  (if h : 0 < q.1.1.numNodes then bcTwoLeafLengthTwist (q.1.2 ⟨0,h⟩) else (0,0),q.2)

theorem measurable_actual_bc_two_leaf_labelled_length_twist :
    Measurable actualBCTwoLeafLabelledLengthTwist := by
  refine Measurable.prodMap (g := id) (show Measurable (fun t : FiniteTree =>
    if h : 0 < t.1.numNodes then bcTwoLeafLengthTwist (t.2 ⟨0,h⟩) else (0,0)) from ?_)
    measurable_id
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  change Measurable (fun x : Coordinates s =>
    if h : 0 < s.numNodes then bcTwoLeafLengthTwist (x ⟨0,h⟩) else (0,0))
  by_cases hs : 0 < s.numNodes
  · simp only [dite_eq_left hs]
    have hEval : Measurable (fun x : Coordinates s => x ⟨0,hs⟩) := measurable_pi_apply _
    exact measurable_bc_two_leaf_length_twist.comp hEval
  · simp only [dite_eq_right hs]
    exact measurable_const

/-- The actual labelled BC size-two measure is precisely ordinary
length and signed inverse trace Lebesgue measure, with both original
nonroot cusp permutations retained as counting measure. -/
theorem actual_bc_two_leaf_labelled_length_twist_pushforward :
    (labelledChartConstant 2 • labelledCellSum 2).map actualBCTwoLeafLabelledLengthTwist =
      ((volume : Measure (ℝ × ℝ)).restrict
        (bcTwoLeafLengthTwist '' actualBCTwoLeafOpenCell)).prod
          (Measure.count : Measure (Equiv.Perm (Fin 2))) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell
  let ν := (Measure.count : Measure (Equiv.Perm (Fin 2)))
  have hm := measurable_actual_bc_two_leaf_labelled_length_twist
  have hRead : actualBCTwoLeafLabelledLengthTwist ∘ Prod.map actualBCTwoLeafTree id =
      Prod.map bcTwoLeafLengthTwist id := by
    funext p
    have hp : 0 < (actualBCTwoLeafTree p.1).1.numNodes := by
      change 0 < actualBCTwoLeafShape.numNodes
      decide
    change (if h : 0 < (actualBCTwoLeafTree p.1).1.numNodes then
      bcTwoLeafLengthTwist ((actualBCTwoLeafTree p.1).2 ⟨0,h⟩) else (0,0),p.2) = _
    rw [dite_eq_left hp]
    rfl
  have hprod : ((μ.prod ν).map (Prod.map bcTwoLeafLengthTwist id)) =
      (μ.map bcTwoLeafLengthTwist).prod ν := by
    rw [← Measure.map_prod_map μ ν measurable_bc_two_leaf_length_twist measurable_id,Measure.map_id]
  rw [actual_bc_labelled_cell_two_leaf,Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm (measurable_actual_bc_two_leaf_tree.prodMap measurable_id),hRead]
  change (2 : ℝ≥0∞) • ((μ.prod ν).map (Prod.map bcTwoLeafLengthTwist id)) = _
  rw [hprod,actual_bc_two_leaf_length_twist_pushforward,Measure.prod_smul_left,smul_smul,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul]

end WP.V5.Brownian.BC.FiniteForestGeometry
