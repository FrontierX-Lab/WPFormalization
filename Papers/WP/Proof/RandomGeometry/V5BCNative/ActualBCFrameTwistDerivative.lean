import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SeparatingTwistTraceDerivative

/-! The unit-speed axial twist differentiates the actual two-crossing
trace by its exact signed commutator coefficient. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.V5.BoundaryRelabelProposal

private theorem diagonal_trace_commutator (C B : SL(2, ℝ)) (l : ℝ) :
    Matrix.trace (C.val * ((diagonal l).val * B.val - B.val * (diagonal l).val)) =
      (Real.exp (l/2) - Real.exp (-l/2)) * (C 1 0 * B 0 1 - C 0 1 * B 1 0) := by
  norm_num [diagonal_val,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.sub_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  rw [← Real.exp_neg,neg_div]
  ring_nf

/-- The time parameter is the physical hyperbolic length along the
normalized diagonal axis. -/
theorem actual_bc_diagonal_twist_trace_derivative (C B : SL(2, ℝ))
    (l : ℝ) (hl : 0 < l) :
    HasDerivAt (fun t : ℝ => Matrix.trace (C * diagonal t * B * (diagonal t)⁻¹).val)
      (Matrix.trace (C.val * ((diagonal l).val * B.val - B.val * (diagonal l).val)) /
        (2 * Real.sinh (l/2))) 0 := by
  rw [diagonal_trace_commutator]
  have hs : 0 < Real.sinh (l/2) := Real.sinh_pos_iff.mpr (half_pos hl)
  have hE : Real.exp (l/2) - Real.exp (-l/2) = 2 * Real.sinh (l/2) := by
    rw [Real.sinh_eq,neg_div]
    ring_nf
  rw [hE,mul_div_cancel_left₀ _ (mul_pos zero_lt_two hs).ne']
  exact hasDerivAt_trace_twiceCrossingHolonomy C B

private theorem trace_commutator_conjugate (C K B P : SL(2, ℝ)) :
    Matrix.trace ((P⁻¹ * C * P).val * (K.val * (P⁻¹ * B * P).val - (P⁻¹ * B * P).val * K.val)) =
      Matrix.trace (C.val * ((P * K * P⁻¹).val * B.val - B.val * (P * K * P⁻¹).val)) := by
  simp only [Matrix.mul_sub,Matrix.trace_sub,← Matrix.SpecialLinearGroup.coe_mul]
  have hl : (P⁻¹ * C * P) * (K * (P⁻¹ * B * P)) =
      P⁻¹ * (C * (P * K * P⁻¹ * B)) * (P⁻¹)⁻¹ := by group
  have hr : (P⁻¹ * C * P) * ((P⁻¹ * B * P) * K) =
      P⁻¹ * (C * (B * (P * K * P⁻¹))) * (P⁻¹)⁻¹ := by group
  rw [hl,hr,trace_conjugate,trace_conjugate]

/-- A conjugate of the diagonal unit-speed twist has the commutator
slope in the same physical frame as the original three matrices. -/
theorem actual_bc_axial_twist_trace_derivative (C K B P : SL(2, ℝ))
    (l : ℝ) (hl : 0 < l) (hK : K = P * diagonal l * P⁻¹) :
    let T (t : ℝ) := P * diagonal t * P⁻¹
    HasDerivAt (fun t : ℝ => Matrix.trace (C * T t * B * (T t)⁻¹).val)
      (Matrix.trace (C.val * (K.val * B.val - B.val * K.val)) / (2 * Real.sinh (l/2))) 0 := by
  dsimp only []
  let C' := P⁻¹ * C * P
  let B' := P⁻¹ * B * P
  have hn (t : ℝ) : C * (P * diagonal t * P⁻¹) * B * (P * diagonal t * P⁻¹)⁻¹ =
      P * (C' * diagonal t * B' * (diagonal t)⁻¹) * P⁻¹ := by
    dsimp only [C',B']
    group
  simp_rw [hn,trace_conjugate]
  have hc := trace_commutator_conjugate C (diagonal l) B P
  rw [← hK] at hc
  rw [← hc]
  exact actual_bc_diagonal_twist_trace_derivative C' B' l hl

end WP.V5.Brownian.BC.FiniteForestGeometry
