import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextGeometric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextRational

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct Filter
open scoped _root_.Topology

theorem theta_toeplitz (Y : ℝ) (hy : Y ∈ Set.Ico 0 y₀) :
    ToeplitzPositive (theta Y) := by
  obtain ⟨q, hm, hp, _, _, _, hprod⟩ := kernel_zeros.2.2.2.2.2 Y hy
  have hr := r_pos Y hy
  let A := fun j => q j / r Y
  have ha (j) : 0 < A j := div_pos (hp _) hr
  have hle (j) : A 0 ≤ A j :=
    div_le_div_of_nonneg_right (hm.monotone (Nat.zero_le _)) hr.le
  have hq := reciprocal_summable_of_positive_product q hp (fun z => K Y z / (a Y : ℂ)) hprod
  have hsum : Summable (fun j => 1 / A j) := by
    convert hq.mul_left (r Y) using 1
    funext j
    simp [A, div_eq_mul_inv]
  have hwhole (w : ℂ) (_hw : ‖w‖ < 1) :
      HasProd (fun j => 1 - w / (A j : ℂ)) (barK Y w) := by
    simp only [barK, hy.2.ne, ite_false]
    convert hprod ((r Y : ℂ) * w) using 1
    funext i
    unfold A
    push_cast
    rw [div_div_eq_mul_div, mul_comm w]
  obtain ⟨δ, hδ, _, hδa, hNZ, hU⟩ :=
    locally_uniform_inverse_product (barK Y) A (A 0) 1 (ha 0) zero_lt_one hle hsum hwhole
  have ht (j : ℕ) : Tendsto (fun s : Finset ℕ => WP.realCoeff (finiteInverse A s) j) atTop
      (𝓝 (theta Y j)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (coefficients_tendsto_inverse (barK Y) (barK_differentiable Y)
        (by rw [barK_zero Y hy]; exact one_ne_zero) A ha δ hδ hδa hNZ hU j)
  intro i j hij n
  exact le_of_tendsto_of_tendsto ((ht i).mul (ht (j + n))) ((ht (i + n)).mul (ht j))
    (Eventually.of_forall fun s => finite_inverse_toeplitz A ha s i j hij n)

theorem rationalTheta_pos (i : ℕ) : 0 < (rationalTheta i : ℝ) := by
  have h : 1 ≤ theta 0 i := piTheta_ge_one 0 ⟨le_rfl, y₀_pos.le⟩ i
  rw [theta_rational] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)

theorem rationalTheta_toeplitz : ToeplitzPositive (fun j => (rationalTheta j : ℝ)) := by
  intro i j hij n
  have h := theta_toeplitz 0 ⟨le_rfl, y₀_pos⟩ i j hij n
  simp only [theta_rational, pow_add] at h
  apply (mul_le_mul_iff_right₀ (show 0 < (Real.pi ^ 2 / 2) ^ (i + j + n) by positivity)).mp
  simp only [pow_add]
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
