import Papers.WP.Proof.Statements.Basic

/-! Differential identities for the actual factorial series defining X and J₀. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

/-- Iterated derivatives of X compose by adding their orders. -/
theorem iteratedDeriv_X_add (n k : ℕ) :
    iteratedDeriv n (iteratedDeriv k X) = iteratedDeriv (n + k) X := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The exact complex differential equation of the paper's X series. -/
theorem X_complex_ode (z : ℂ) : z * iteratedDeriv 2 X z + X z = 0 := by
  have hseries := Complex.taylorSeries_eq_of_entire' (iteratedDeriv_X_differentiable 2)
    (c := 0) (z := z)
  have he : -z * iteratedDeriv 2 X z = X z := by
    rw [← hseries, ← tsum_mul_left]
    conv_rhs => unfold X
    apply tsum_congr
    intro n
    rw [iteratedDeriv_X_add, show n + 2 = (n + 1) + 1 by omega,
      iteratedDeriv_X_succ_zero]
    simp only [sub_zero, pow_succ]
    field_simp
  linear_combination -he

/-- Differentiating the exact ODE gives a recurrence for all complex jets. -/
theorem X_complex_ode_iterated (n : ℕ) (z : ℂ) :
    z * iteratedDeriv (n + 2) X z + (n : ℂ) * iteratedDeriv (n + 1) X z +
      iteratedDeriv n X z = 0 := by
  induction n generalizing z with
  | zero => simpa using X_complex_ode z
  | succ n ih =>
      have he : (fun z : ℂ => z * iteratedDeriv (n + 2) X z +
          (n : ℂ) * iteratedDeriv (n + 1) X z + iteratedDeriv n X z) = fun _ => 0 :=
        funext ih
      have hd := (((hasDerivAt_id z).mul
        (iteratedDeriv_X_differentiable (n + 2) z).hasDerivAt).add
          ((iteratedDeriv_X_differentiable (n + 1) z).hasDerivAt.const_mul (n : ℂ))).add
            (iteratedDeriv_X_differentiable n z).hasDerivAt
      have hzero := hd.deriv
      change deriv (fun w : ℂ => w * iteratedDeriv (n + 2) X w +
        (n : ℂ) * iteratedDeriv (n + 1) X w + iteratedDeriv n X w) z = _ at hzero
      rw [he, deriv_const] at hzero
      simp only [← iteratedDeriv_succ, id_eq, Nat.cast_add, Nat.cast_one] at hzero ⊢
      linear_combination -hzero

/-- Exact bridge from the standard order-zero series to the X coordinate. -/
theorem besselJ0_eq_X_deriv_square (z : ℂ) : besselJ₀ z = deriv X (z ^ 2 / 4) := by
  have hf : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z ^ 2 / 4) hf, besselJ₀]
  apply tsum_congr
  intro n
  rw [← iteratedDeriv_succ', iteratedDeriv_X_succ_zero]
  simp only [sub_zero]
  have hp : (z / 2) ^ (2 * n) = (z ^ 2 / 4) ^ n := by
    rw [pow_mul]
    congr 1
    ring
  rw [hp]
  ring

end WP.Analysis
