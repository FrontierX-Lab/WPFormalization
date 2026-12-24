import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendFlux

/-! The first curvature coefficient is a single wedge against the curvature direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ContinuousAlternatingMap
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

private theorem bend_angle_step (Q : Alt d 2) (θ : Alt d 1) (j : ℕ) :
    W (2 * j + 1) 2 (W (2 * j) 1 (power Q j) θ) Q =
      W (2 * (j + 1)) 1 (power Q (j + 1)) θ := by
  have he : W 1 2 θ Q = W 2 1 Q θ := by
    have hc := actualRealContinuousWedge_comm θ Q
    norm_num at hc
    exact hc
  exact (actualRealContinuousWedge_assoc (power Q j) θ Q).trans
    ((congrArg (W (2 * j) 3 (power Q j)) he).trans
      (actualRealContinuousWedge_assoc (power Q j) Q θ).symm)

theorem transgress_stationary (Q : Alt d 2) (θ : Alt d 1) (j : ℕ) :
    transgress Q 0 θ j = ((j : ℝ) + 1) • W (2 * j) 1 (power Q j) θ := by
  induction j with
  | zero => simp [transgress]
  | succ j ih =>
    rw [transgress, add_zero, ih, map_smul, _root_.smul_apply, bend_angle_step,
      Nat.cast_succ, add_smul ((j : ℝ) + 1), one_smul]

private theorem bendPoly_step (Q T : Alt d 2) (θ : Alt d 1) (j : ℕ)
    (L : Alt d (2 * (j + 1) + 1) →L[ℝ] ℝ) :
    (bendPoly Q T θ (j + 1) L).coeff 1 =
      (bendPoly Q T θ j (L.comp ((W (2 * j + 1) 2).flip Q))).coeff 1 +
      ((j : ℝ) + 1) * L (W (2 * j + 1) 2 (W (2 * j) 1 (power Q j) θ) T) := by
  rw [bendPoly, coeff_add, coeff_C_of_ne_zero one_ne_zero, add_zero, coeff_add,
    coeff_X_mul _ 0, coeff_zero_eq_eval_zero, bendPoly_eval, zero_smul,
    transgress_stationary, map_smul, smul_eq_mul]
  rfl

theorem bendPoly_one (Q T : Alt d 2) (θ : Alt d 1) (j : ℕ)
    (L : Alt d (2 * (j + 1) + 1) →L[ℝ] ℝ) :
    (bendPoly Q T θ (j + 1) L).coeff 1 =
      (((j : ℝ) + 2) * (j + 1) / 2) *
        L (W (2 * j + 1) 2 (W (2 * j) 1 (power Q j) θ) T) := by
  induction j with
  | zero =>
    rw [bendPoly_step, bendPoly, coeff_C_of_ne_zero one_ne_zero, Nat.cast_zero]
    ring
  | succ j ih =>
    have he : W (2 * (j + 1) + 1) 2
        (W (2 * j + 1) 2 (W (2 * j) 1 (power Q j) θ) T) Q =
        W (2 * (j + 1) + 1) 2 (W (2 * (j + 1)) 1 (power Q (j + 1)) θ) T := by
      rw [← bend_angle_step]
      exact wedge_exchange _ _ _
    rw [bendPoly_step, ih, Nat.cast_succ]
    refine Eq.trans (congrArg₂ (· + ·) (congrArg (fun x =>
      (((j : ℝ) + 2) * (j + 1) / 2) * L x) he) rfl) ?_
    ring

/-- Curvature readout with exactly one insertion of a two-form. -/
def bendLinear (Q : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) : Alt d 2 →L[ℝ] ℝ := by
  cases d with
  | zero => exact 0
  | succ i =>
    cases i with
    | zero => exact 0
    | succ j =>
      exact (((j : ℝ) + 2) * (j + 1) / 2) •
        (bendPair ξ).comp (W (2 * j + 1) 2 (W (2 * j) 1 (power Q j) θ))

theorem bendCoeff_one (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    bendCoeff Q T θ ξ 1 = bendLinear Q θ ξ T := by
  cases d with
  | zero => exact coeff_zero _
  | succ i =>
    change (bendPoly Q T θ i (bendPair ξ)).coeff 1 = _
    cases i with
    | zero =>
      rw [bendPoly, coeff_C_of_ne_zero one_ne_zero]
      rfl
    | succ j => exact bendPoly_one Q T θ j (bendPair ξ)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
