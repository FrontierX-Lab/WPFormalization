import Mathlib

/-! The actual scalar multiplier and Chebyshev truncation, rather than arbitrary
trace functions. All fields below are ordinary test-function admissibility
conditions from the source. No geometric or spectral conclusion is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set MeasureTheory Polynomial
open scoped Topology

/-- Ordinary real convolution, with precisely the paper's Lebesgue normalization. -/
def selfConvolution (b₀ : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v, b₀ v * b₀ (u - v)

/-- A choice of the paper's fixed admissible test. This is a test-function
specification; it does not construct a surface, a trace, or an exceptional measure. -/
structure HuangMultiplier where
  b₀ : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) b₀
  compactSupport : HasCompactSupport b₀
  even : Function.Even b₀
  nonneg : ∀ u, 0 ≤ b₀ u
  L : ℝ
  L_pos : 0 < L
  support_h : Function.support (selfConvolution b₀) ⊆ Icc (-L) L
  integral_h : (∫ u, selfConvolution b₀ u) = 1

namespace HuangMultiplier

def h (b : HuangMultiplier) : ℝ → ℝ := selfConvolution b.b₀

/-- The complex Fourier transform with exponent -iru, also at imaginary r. -/
def f (b : HuangMultiplier) (r : ℂ) : ℂ :=
  ∫ u : ℝ, (b.h u : ℂ) * Complex.exp (-Complex.I * r * (u : ℂ))

def imaginaryValue (b : HuangMultiplier) (τ : ℝ) : ℝ :=
  ∫ u : ℝ, b.h u * Real.cosh (τ * u)

def endpoint (b : HuangMultiplier) : ℝ := b.imaginaryValue (1 / 2)

end HuangMultiplier

end WP.V5.Task2.CriticalMoving
