import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.Geometry.HoroballPeriodStrip

/-! Correcting a change of marked cusp frame by an actual unit turn
places the remaining translation in a compact horizontal interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (unipotent_continuous unipotent_zero)
open WP.Geometry.HyperbolicCusps

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "U" => WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent

private def projectedUnipotent : Multiplicative ℝ →* PSL2 where
  toFun t := q (U t.toAdd)
  map_one' := by change q (U 0) = 1; rw [unipotent_zero, map_one]
  map_mul' s t := by
    have h : U (s.toAdd + t.toAdd) = U s.toAdd * U t.toAdd := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    change q (U (s.toAdd + t.toAdd)) = _
    rw [h, map_mul]

/-- The compact interval of literal unit-width horizontal translations. -/
def projectiveParabolicInterval : Set PSL2 := (fun t : ℝ => q (U t)) '' Icc 0 1

theorem isCompact_projectiveParabolicInterval : IsCompact projectiveParabolicInterval :=
  isCompact_Icc.image (QuotientGroup.continuous_mk.comp unipotent_continuous)

/-- Conjugate directed unit peripheral holonomies have the same sign.
The same deck turn reduces every such physical frame change to the
literal compact unit horizontal interval. -/
theorem projective_unit_parabolic_frame_reduce_by_period
    (e f : ℝ) (he : |e| = 1) (hf : |f| = 1) (g : PSL2)
    (hg : q (U e) = g * q (U f) * g⁻¹) :
    ∃ m : ℤ, (q (U e)) ^ m * g ∈ projectiveParabolicInterval := by
  have hne : e ≠ 0 := by intro h; rw [h, abs_zero] at he; norm_num at he
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
  change q A = g at hA
  have hSL : U e = A * U f * A⁻¹ := by
    have h : q (U e) = q (A * U f * A⁻¹) := by
      simpa only [map_mul, map_inv, hA] using hg
    change (QuotientGroup.mk (U e) : PSL2) = QuotientGroup.mk (A * U f * A⁻¹) at h
    rcases sl_mk_eq_sign (U e) (A * U f * A⁻¹) h with heq | heq
    · exact heq
    · have ht := congrArg (fun B : SL(2, ℝ) => Matrix.trace B.val) heq
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, trace_conjugate] at ht
      norm_num [unipotent, Matrix.trace_fin_two] at ht
  have hM : U e * A = A * U f := by
    rw [hSL]
    group
  have h00 := congrArg (fun B : SL(2, ℝ) => B.val 0 0) hM
  have h01 := congrArg (fun B : SL(2, ℝ) => B.val 0 1) hM
  change ((U e).val * A.val) 0 0 = (A.val * (U f).val) 0 0 at h00
  change ((U e).val * A.val) 0 1 = (A.val * (U f).val) 0 1 at h01
  have hLower : A 1 0 = 0 := by
    norm_num [unipotent, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00.resolve_left hne
  have hOff : e * A 1 1 = A 0 0 * f := by
    norm_num [unipotent, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith only [h01]
  have hDet : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hLower, mul_zero, sub_zero] using A.property
  have hDir : e = f := by
    have hEq : e = f * A 0 0 ^ 2 := by
      linear_combination -e * hDet + A 0 0 * hOff
    have hAbs : A 0 0 ^ 2 = 1 := by
      have h := congrArg abs hEq
      simpa only [he, abs_mul, hf, abs_of_nonneg (sq_nonneg (A 0 0)), one_mul] using h.symm
    simpa only [hAbs, mul_one] using hEq
  rw [← hDir] at hM
  obtain ⟨t, ht | ht⟩ := signed_unipotent_of_commute e hne A hM
  all_goals
    have hG : g = q (U t) := by
      rw [← hA, ht] <;> exact projective_class_neg_eq (U t)
    obtain ⟨m, hm⟩ := exists_integer_horizontal_reduce e t hne
    have hm' : (m : ℝ) * e + t ∈ Icc 0 1 := by
      rw [he, add_comm] at hm
      exact Ico_subset_Icc_self hm
    refine ⟨m, (m : ℝ) * e + t, hm', ?_⟩
    rw [hG]
    have h := map_zpow projectedUnipotent (Multiplicative.ofAdd e) m
    change q (U (m • e)) = (q (U e)) ^ m at h
    rw [← h]
    change projectedUnipotent (Multiplicative.ofAdd ((m : ℝ) * e + t)) =
      projectedUnipotent (Multiplicative.ofAdd (m • e)) *
        projectedUnipotent (Multiplicative.ofAdd t)
    rw [← map_mul, zsmul_eq_mul]
    rfl

end WP.V5.Local.BorderedSource
