import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextGenusThree

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem sharp_kernel_one : 161 / 250 ≤ weight 0 1 ∧ weight 0 1 ≤ 129 / 200 := by
  have h₀ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos⟩
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hX : (iteratedDeriv 2 X 0).re = -1 := by
    rw [iteratedDeriv_X_zero_re 2 (by norm_num)]
    norm_num
  simp only [weight, theta_one 0 h₀, Complex.ofReal_zero, hX, a_zero, r_zero_parameter,
    one_ne_zero, ite_false, Nat.sub_self, WP.Analysis.theta_zero_closed 0 hc]
  constructor <;> nlinarith [Real.pi_lt_d4, Real.pi_gt_d4]

theorem alternating_range (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hm : ∀ j, f (j + 1) ≤ f j)
    (n i : ℕ) : 0 ≤ ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * f (i + j) ∧
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * f (i + j) ≤ f i := by
  induction n generalizing i with
  | zero => simp [hf]
  | succ n ih =>
    have h := ih (i + 1)
    rw [Finset.sum_range_succ']
    have he (k : ℕ) : (-1 : ℝ) ^ (k + 1) * f (i + (k + 1)) =
        -((-1 : ℝ) ^ k * f (i + 1 + k)) := by
      rw [show i + (k + 1) = i + 1 + k by omega, pow_succ]
      ring
    simp only [he, Finset.sum_neg_distrib, pow_zero, one_mul, Nat.add_zero]
    constructor <;> linarith [hm i]

def absoluteDilaton (j : ℕ) : ℝ :=
  (Real.pi ^ 2 / 2) ^ j / ((j.factorial : ℝ) * oddFactorial (j + 1))

theorem dilaton_zero_eq (j : ℕ) :
    dilatonCoeff 0 (j + 1) = (-1 : ℝ) ^ j * absoluteDilaton j := by
  rw [dilatonCoeff, Complex.ofReal_zero, iteratedDeriv_X_zero_re _ (by omega),
    Nat.add_sub_cancel, r_zero_parameter, a_zero, absoluteDilaton]
  ring

theorem absoluteDilaton_antitone (j : ℕ) :
    0 ≤ absoluteDilaton j ∧ absoluteDilaton (j + 1) ≤ absoluteDilaton j := by
  have ho : 0 < (oddFactorial (j + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero _))
  unfold absoluteDilaton
  refine ⟨by positivity, ?_⟩
  rw [Nat.factorial_succ, oddFactorial_succ (j + 1), pow_succ]
  push_cast
  field_simp
  nlinarith [Real.pi_lt_d4, Real.pi_pos, Nat.cast_nonneg (α := ℝ) j]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
