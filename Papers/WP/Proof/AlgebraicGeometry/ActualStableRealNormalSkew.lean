import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPowers

/-! For a fixed exterior axis longer powers increase the trace of the other waist. -/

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

open Real

def skew (P : SL(2, ℝ)) (x : ℝ) :=
  exp (x / 2) * (P 0 0 / P 1 0) - P 0 1 / P 1 1 / exp (x / 2)

theorem skew_formula {P : SL(2, ℝ)} (h : aligned P) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    -tau (slide (peripheral P y) (-x)) =
      peripheral P y 1 0 * skew P x -
        rate (peripheral P y) * (exp (x / 2) + (exp (x / 2))⁻¹) := by
  let A := peripheral P y
  have hc := peripheral_col_pos h hy
  have ht : tau A = rate A + (rate A)⁻¹ := by
    unfold A
    rw [peripheral_trace, peripheral_rate _ hy, Real.cosh_eq, ← exp_neg, neg_neg]
    ring
  obtain ⟨hl, hr⟩ := peripheral_ratios h hy
  have h₀ : A 0 0 = A 1 0 * (P 0 1 / P 1 1) + rate A := by
    have e := (div_eq_iff hc.ne').mp hl
    unfold A
    linarith
  have h₁ : A 1 1 = rate A - A 1 0 * (P 0 0 / P 1 0) := by
    have e := (div_eq_iff hc.ne').mp hr
    unfold tau A at ht
    unfold A
    linarith
  obtain ⟨e, _, _, f⟩ := slide_entries A (-x)
  change -tau (slide A (-x)) = A 1 0 * skew P x - rate A * _
  rw [tau, e, f, neg_div, exp_neg, div_inv_eq_mul, h₀, h₁, skew]
  ring

theorem column_lt {P : SL(2, ℝ)} (h : aligned P) {y z : ℝ} (hyz : y < z) :
    peripheral P y 1 0 < peripheral P z 1 0 := by
  rw [peripheral_column, peripheral_column]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr (by linarith))
    (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) h.2.2.1) h.2.2.2)

theorem rate_lt {P : SL(2, ℝ)} {y z : ℝ} (hy : 0 < y) (hyz : y < z) :
    rate (peripheral P z) < rate (peripheral P y) := by
  rw [peripheral_rate _ hy, peripheral_rate _ (hy.trans hyz), exp_lt_exp]
  linarith

theorem skew_pos {P : SL(2, ℝ)} (h : aligned P) {y x : ℝ} (hy : 0 < y)
    (ha : neighbors (peripheral P y) x) : 0 < skew P x := by
  apply pos_of_mul_pos_right _ (peripheral_col_pos h hy).le
  have h₁ := skew_formula h hy x
  have h₂ := mul_pos (rate_pos (peripheral P y))
    (add_pos (exp_pos (x / 2)) (inv_pos.mpr (exp_pos (x / 2))))
  linarith [ha.right]

theorem right_strict {P : SL(2, ℝ)} (h : aligned P) {y z x : ℝ} (hy : 0 < y)
    (ha : neighbors (peripheral P y) x) (hyz : y < z) :
    tau (slide (peripheral P z) (-x)) < tau (slide (peripheral P y) (-x)) := by
  rw [← neg_lt_neg_iff, skew_formula h hy, skew_formula h (hy.trans hyz)]
  exact sub_lt_sub (mul_lt_mul_of_pos_right (column_lt h hyz) (skew_pos h hy ha))
    (mul_lt_mul_of_pos_right (rate_lt hy hyz) (by positivity))

end WP.Geometry.HyperbolicGaps.Normal
