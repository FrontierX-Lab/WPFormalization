import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialObjects
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A fixed smooth, even, nonnegative unit-integral multiplier for the
Huang trace tests. The normalization is with respect to Lebesgue measure. -/
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Spectral

/-- A concrete bump for the ordinary smoothing choice in the trace proof. -/
def normalizedHuangBump : HuangBump :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  { toFun := b.normed volume
    smooth := b.contDiff_normed
    compact_support := b.hasCompactSupport_normed
    even := b.normed_neg
    nonneg := b.nonneg_normed
    integral_one := b.integral_normed }

end WP.V5.Spectral
