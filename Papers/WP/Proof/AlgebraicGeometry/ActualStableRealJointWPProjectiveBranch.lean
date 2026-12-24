import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPHolonomyVariation

/-! The sign arising from the logarithm branch disappears in the projective frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedWP.TraceCoordinates

theorem branch_phase {a b : ℂ} (h : Complex.exp a = Complex.exp b) (θ : ℝ) :
    phase (branchAngle a θ) = phase (branchAngle b θ) := by
  have hr : Real.exp a.re = Real.exp b.re := by
    rw [← Complex.norm_exp, ← Complex.norm_exp, h]
  apply mul_right_cancel₀ (show -Complex.I * Complex.exp a ≠ 0 from
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero a))
  rw [phase_scale, h, phase_scale, hr]

theorem turn_sign {a b : ℝ} (h : phase a = phase b) :
    turn a = turn b ∨ turn a = -turn b := by
  unfold phase at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · have hc := congrArg Complex.re he
    have hs := congrArg Complex.im he
    have hc' : Real.cos a = Real.cos b := by
      simpa [-Complex.ofReal_cos] using hc
    have hs' : Real.sin a = Real.sin b := by
      simpa [-Complex.ofReal_sin] using hs
    left
    rw [turn, turn, hc', hs']
  have hc := congrArg Complex.re he
  have hs := congrArg Complex.im he
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at hc hs
  right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn] <;> linarith

theorem branch_projective {z a b : ℂ} (hz : 0 < z.im)
    (h : Complex.exp a = Complex.exp b) (θ : ℝ) :
    proj (halfFrame z (branchAngle a θ)) = proj (halfFrame z (branchAngle b θ)) := by
  rcases turn_sign (branch_phase h θ) with ht | ht
  · apply congrArg proj
    apply Subtype.ext
    rw [halfFrame_matrix _ hz, halfFrame_matrix _ hz, model, model, ht]
  have hn : halfFrame z (branchAngle a θ) = -halfFrame z (branchAngle b θ) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg, halfFrame_matrix _ hz, halfFrame_matrix _ hz,
      model, model, ht, mul_neg]
  rw [hn]
  exact projective_class_neg_eq _

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
