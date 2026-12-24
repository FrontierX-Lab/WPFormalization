import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafFoldMatrices
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafTraceDifferential

/-! The commutator of the actual cubic-frame fold matrices gives the true
two-trace twist coefficient in the original log lambda coordinates. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The second shifted trace reads the actual root and right leaf
generators. -/
theorem bc_two_leaf_root_right_pair_trace (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Matrix.trace (bcChildFoldSL 0 (Real.log (x/y)) * bcChildFoldSL 2 (-Real.log x)).val =
      2 - (x+y+1)^2 / y := by
  rw [Matrix.SpecialLinearGroup.coe_mul,bc_root_fold_matrix _ (div_pos hx hy),
    bc_right_fold_matrix x hx]
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  change (-(x/y)*2 + (x/y)*(-x⁻¹)) + ((-(x/y)-2-(x/y)⁻¹)*x + (x/y+2)*0) = _
  field_simp [hx.ne',hy.ne']
  ring

/-- The first actual Fenchel–Nielsen twist commutator coefficient and
the two-log-ratio coordinate determinant have identical magnitude. -/
theorem bc_two_leaf_fold_commutator_trace (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let C := (bcChildFoldSL 0 (Real.log (x/y))).val
    let A := (bcChildFoldSL 1 (Real.log y)).val
    let B := (bcChildFoldSL 2 (-Real.log x)).val
    let s := x+y+1
    Matrix.trace (C * ((A*B)*B - B*(A*B))) =
      -((s^2/(x*y)) * (s^2/y) * (1+x-y)/s) := by
  dsimp only []
  rw [bc_root_fold_matrix _ (div_pos hx hy),bc_left_fold_matrix y hy,bc_right_fold_matrix x hx]
  have hs : 0 < x + y + 1 := by positivity
  norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  set s := x + y + 1
  have hS : s ≠ 0 := hs.ne'
  field_simp [hx.ne',hy.ne',hS]
  dsimp only [s]
  ring

/-- Exact signed relation between the observed fold commutator and the
derivative of the two trace coordinates. -/
theorem bc_two_leaf_trace_pair_derivative_matches_fold_commutator (p : ℝ × ℝ) :
    let C := (bcChildFoldSL 0 (p.1-p.2)).val
    let A := (bcChildFoldSL 1 p.2).val
    let B := (bcChildFoldSL 2 (-p.1)).val
    LinearMap.det (bcTwoLeafTracePairDerivative p).toLinearMap =
      -Matrix.trace (C * ((A*B)*B - B*(A*B))) := by
  dsimp only []
  rw [bc_two_leaf_trace_pair_derivative_det]
  have h := bc_two_leaf_fold_commutator_trace (Real.exp p.1) (Real.exp p.2)
    (Real.exp_pos _) (Real.exp_pos _)
  rw [← Real.exp_sub,Real.log_exp,Real.log_exp,Real.log_exp] at h
  rw [h,neg_neg]
  rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
