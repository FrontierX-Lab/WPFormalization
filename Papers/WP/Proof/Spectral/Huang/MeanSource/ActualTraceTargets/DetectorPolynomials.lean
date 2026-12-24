import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects
import Mathlib.Algebra.Polynomial.Div

/-! Literal Huang6.15 binomial detector. This file proves only the exact
zero-value/quotient dictionary, not the detector estimates or a spectral bound. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ActualTraceReview
open Polynomial Real Finset CriticalMeanProof

def detectorIndex (theta : ℝ) (Q : ℕ) : ℕ := ⌈theta*(Q:ℝ)⌉₊

def detectorPolynomial (a theta : ℝ) (Q : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Icc (detectorIndex theta Q) Q,
    C (Q.choose j:ℝ)*(C a⁻¹*Polynomial.X)^j*(1-C a⁻¹*Polynomial.X)^(Q-j)

def detectorQuotient (a theta : ℝ) (Q : ℕ) : Polynomial ℝ :=
  (detectorPolynomial a theta Q).divX

/-- The quotient at zero is polynomial continuation, not division by zero. -/
theorem detectorPolynomial_coeff_zero (a theta : ℝ) (Q : ℕ)
    (hk : 1 ≤ detectorIndex theta Q) :
    (detectorPolynomial a theta Q).coeff 0=0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [detectorPolynomial,eval_finsetSum]
  apply sum_eq_zero
  intro j hj
  have hj0 : j≠0 := by have hh := (mem_Icc.mp hj).1;omega
  simp [hj0]

theorem X_mul_detectorQuotient (a theta : ℝ) (Q : ℕ)
    (hk : 1 ≤ detectorIndex theta Q) :
    Polynomial.X*detectorQuotient a theta Q=detectorPolynomial a theta Q := by
  have h := X_mul_divX_add (detectorPolynomial a theta Q)
  rw [detectorPolynomial_coeff_zero a theta Q hk,C_0,add_zero] at h
  exact h

theorem detectorQuotient_eval (a theta : ℝ) (Q : ℕ)
    (hk : 1 ≤ detectorIndex theta Q) (x : ℝ) (hx : x≠0) :
    (detectorQuotient a theta Q).eval x=(detectorPolynomial a theta Q).eval x/x := by
  have h := congrArg (fun p:Polynomial ℝ=>p.eval x) (X_mul_detectorQuotient a theta Q hk)
  simp only [eval_mul,eval_X] at h
  apply (eq_div_iff hx).mpr
  simpa only [mul_comm] using h

def detectorBeta (b : HuangBump) (epsilon : ℝ) : ℝ :=
  exceptionalMultiplier b (1/4-epsilon)
def detectorTheta (b : HuangBump) (epsilon : ℝ) : ℝ :=
  (1+detectorBeta b epsilon)/(2*huangMultiplierA b)
def detectorGap (b : HuangBump) (epsilon : ℝ) : ℝ :=
  (detectorBeta b epsilon-1)/(2*huangMultiplierA b)
def detectorKappa (b : HuangBump) (epsilon : ℝ) : ℝ :=
  detectorGap b epsilon^2/4

def detectorWindowDegree (b : HuangBump) (epsilon : ℝ) : ℕ :=
  max 2 ⌈1+2*(1-detectorTheta b epsilon)/detectorGap b epsilon⌉₊

def detectorDegreeThreshold (b : HuangBump) (L epsilon : ℝ) : ℕ :=
  max (detectorWindowDegree b epsilon)
    (max ⌈log 2/(8*detectorKappa b epsilon)⌉₊ ⌈log 2/(2*sqrt epsilon*L)⌉₊)

end WP.V5.Spectral.ActualTraceReview
