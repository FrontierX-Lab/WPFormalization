import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The scalar two-dimensional Euclidean case of Morse–Sard. This is
independent of hyperbolic surfaces and of any isoperimetric estimate. -/

namespace WP.External.Classical

open Set MeasureTheory

/-- The critical values of a real (C^2) function on an open subset of the
plane have Lebesgue outer measure zero. See A. Sard, *The measure of the
critical values of differentiable maps*, Bull. AMS 48 (1942), 883–890,
§1 and Theorems 6.1 and 7.1, DOI 10.1090/S0002-9904-1942-07811-6.
The equidimensional result in Mathlib's Jacobian file does not apply
to a two-dimensional domain and a one-dimensional target. -/
def ScalarPlanarSard : Prop :=
  ∀ (U : Set ℂ), IsOpen U → ∀ (g : ℂ → ℝ), ContDiffOn ℝ 2 g U →
    volume (g '' {x ∈ U | fderiv ℝ g x = 0}) = 0

end WP.External.Classical
