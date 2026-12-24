import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalHidden

/-! The two ideal endpoints of an exterior cuff in the oriented boundary frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

open WP.Geometry.HyperbolicModel.Axial.Classification Real

def peripheral (P : SL(2, ℝ)) (y : ℝ) := P * diagonal (-y) * P⁻¹

theorem peripheral_length (P : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    traceLength (peripheral P y) = y := by
  rw [traceLength, peripheral, trace_conjugate, trace_diagonal, neg_div, cosh_neg,
    abs_of_pos (mul_pos (by norm_num) (Real.cosh_pos _)), mul_div_cancel_left₀ _ (by norm_num),
    arcosh_cosh (by positivity), mul_div_cancel₀ _ (by norm_num)]

theorem peripheral_rate (P : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    rate (peripheral P y) = exp (-(y / 2)) := by rw [rate, peripheral_length P hy]

theorem peripheral_trace (P : SL(2, ℝ)) (y : ℝ) :
    tau (peripheral P y) = 2 * cosh (y / 2) := by
  rw [tau, ← Matrix.trace_fin_two, peripheral, trace_conjugate, trace_diagonal,
    neg_div, cosh_neg]

theorem peripheral_column (P : SL(2, ℝ)) (y : ℝ) :
    peripheral P y 1 0 = -2 * P 1 0 * P 1 1 * sinh (y / 2) := by
  rw [peripheral, frameTranslation_val, neg_div, Real.sinh_neg]
  simp

theorem peripheral_col_pos {P : SL(2, ℝ)} (h : aligned P) {y : ℝ} (hy : 0 < y) :
    0 < peripheral P y 1 0 := by
  rw [peripheral_column]
  exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) h.2.2.1)
    h.2.2.2) (Real.sinh_pos_iff.mpr (by positivity))

theorem peripheral_ratios {P : SL(2, ℝ)} (h : aligned P) {y : ℝ} (hy : 0 < y) :
    (peripheral P y 0 0 - rate (peripheral P y)) / peripheral P y 1 0 = P 0 1 / P 1 1 ∧
    (peripheral P y 0 0 - (rate (peripheral P y))⁻¹) / peripheral P y 1 0 = P 0 0 / P 1 0 := by
  have h₀ := peripheral_col_pos h hy
  obtain ⟨_, _, hc, hd⟩ := h
  have e := P.property
  rw [Matrix.det_fin_two] at e
  rw [div_eq_div_iff h₀.ne' hd.ne, div_eq_div_iff h₀.ne' hc.ne',
    peripheral_rate _ hy, peripheral_column, ← Real.exp_neg, neg_neg]
  have he : peripheral P y 0 0 =
      cosh (y / 2) - frameSeparation P * sinh (y / 2) := by
    rw [peripheral, frameTranslation_val, neg_div, cosh_neg, Real.sinh_neg]
    simp [sub_eq_add_neg]
  rw [he, frameSeparation, Real.cosh_eq, Real.sinh_eq]
  constructor
  · linear_combination -P 1 1 * (exp (y / 2) - exp (-(y / 2))) / 2 * e
  linear_combination P 1 0 * (exp (y / 2) - exp (-(y / 2))) / 2 * e

theorem peripheral_shadow {P : SL(2, ℝ)} (h : aligned P) {y : ℝ} (hy : 0 < y) :
    {s | polynomial P⁻¹ (exp s) < 0} =
      Ioo (farTip (peripheral P y)) (leftTip (peripheral P y)) := by
  have hl := peripheral_ratios h hy
  obtain ⟨ha, hb, hc, hd⟩ := h
  ext s
  rw [mem_ofPred_eq, ← direct_iff ⟨ha, hb, hc, hd⟩, mem_Ioo, farTip, leftTip,
    hl.1, hl.2, log_lt_iff_lt_exp (div_pos ha hc),
    lt_log_iff_exp_lt (div_pos_of_neg_of_neg hb hd), div_lt_iff₀ hc, lt_div_iff_of_neg hd,
    direct, ldiff, rdiff, sub_neg, sub_neg, lt_div_iff₀ (exp_pos _)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end WP.Geometry.HyperbolicGaps.Normal
