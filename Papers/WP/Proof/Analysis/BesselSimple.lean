import Papers.WP.Proof.Analysis.BesselODE

/-! Simplicity of the zeros of the actual complex J₀ series. -/
noncomputable section
namespace WP.Analysis

/-- At a nonzero point, X' and X'' cannot vanish simultaneously. The exact
ODE makes every higher jet vanish otherwise, contradicting X'(0)=1. -/
theorem derivX_zero_simple (z : ℂ) (hz0 : z ≠ 0) (hz : deriv X z = 0) :
    iteratedDeriv 2 X z ≠ 0 := by
  intro htwo
  have hjets : ∀ n : ℕ, iteratedDeriv (n + 1) X z = 0 ∧
      iteratedDeriv (n + 2) X z = 0 := by
    intro n
    induction n with
    | zero => simpa only [Nat.zero_add, iteratedDeriv_one] using And.intro hz htwo
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have h := X_complex_ode_iterated (n + 1) z
        simp only [ih.1, ih.2, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hz0
  have hf : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  have ht := Complex.taylorSeries_eq_of_entire' hf (c := z) (z := 0)
  have hterm (n : ℕ) : iteratedDeriv n (deriv X) z = 0 := by
    rw [← iteratedDeriv_succ']
    exact (hjets n).1
  simp only [hterm, mul_zero, zero_mul, tsum_zero] at ht
  have hzero : deriv X (0 : ℂ) = 1 := by
    simpa only [Nat.zero_add, iteratedDeriv_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
      iteratedDeriv_X_succ_zero 0
  exact zero_ne_one (ht.trans hzero)

/-- Every nonzero zero of the standard complex order-zero Bessel series is
simple; the statement covers the whole complex plane. -/
theorem besselJ0_zero_simple_proved (z : ℂ) (hz0 : z ≠ 0) (hz : besselJ₀ z = 0) :
    deriv besselJ₀ z ≠ 0 := by
  have hw : z ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 hz0) (by norm_num)
  have hroot : deriv X (z ^ 2 / 4) = 0 := by
    rw [← besselJ0_eq_X_deriv_square]
    exact hz
  have hnonzero := derivX_zero_simple (z ^ 2 / 4) hw hroot
  have hf : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  have hp : HasDerivAt (fun z : ℂ => z ^ 2 / 4) (z / 2) z := by
    convert (hasDerivAt_pow 2 z).div_const 4 using 1
    ring
  have hd := (hf (z ^ 2 / 4)).hasDerivAt.comp z hp
  have he : besselJ₀ = fun z : ℂ => deriv X (z ^ 2 / 4) :=
    funext besselJ0_eq_X_deriv_square
  have hderiv : deriv besselJ₀ z = iteratedDeriv 2 X (z ^ 2 / 4) * (z / 2) := by
    rw [he]
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] using hd.deriv
  rw [hderiv]
  exact mul_ne_zero hnonzero (div_ne_zero hz0 (by norm_num))

end WP.Analysis
