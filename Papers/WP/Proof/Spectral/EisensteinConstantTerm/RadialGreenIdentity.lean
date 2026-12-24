import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! The bilinear radial Green identity with the literal complex
conjugation and boundary order used in the cusp cutoff calculation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- For the positive hyperbolic operator the width-one radial density
cancels the factor `y²` and leaves this original Green boundary term. -/
theorem radial_green_identity (u v : ℝ→ℂ)
    (u₁ v₁ u₂ v₂ : ℝ→ℂ)
    (hu : ∀ y, HasDerivAt u (u₁ y) y) (hv : ∀ y, HasDerivAt v (v₁ y) y)
    (hu₁ : ∀ y, HasDerivAt u₁ (u₂ y) y) (hv₁ : ∀ y, HasDerivAt v₁ (v₂ y) y)
    (hu₂ : Continuous u₂) (hv₂ : Continuous v₂) (a b : ℝ) :
    (∫ y in a..b, conj (u y)*v₂ y-conj (u₂ y)*v y) =
      (conj (u b)*v₁ b-conj (u₁ b)*v b)-(conj (u a)*v₁ a-conj (u₁ a)*v a) := by
  let c := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  let B (y : ℝ) := conj (u y)*v₁ y-conj (u₁ y)*v y
  let I (y : ℝ) := conj (u y)*v₂ y-conj (u₂ y)*v y
  have hC : Continuous I := by
    exact ((Complex.continuous_conj.comp (continuous_iff_continuousAt.mpr
      fun y => (hu y).continuousAt)).mul hv₂).sub
      ((Complex.continuous_conj.comp hu₂).mul (continuous_iff_continuousAt.mpr
        fun y => (hv y).continuousAt))
  have hDer (y : ℝ) : HasDerivAt B (I y) y := by
    have hU := c.hasFDerivAt.comp_hasDerivAt y (hu y)
    have hU₁ := c.hasFDerivAt.comp_hasDerivAt y (hu₁ y)
    have h := (hU.mul (hv₁ y)).sub (hU₁.mul (hv y))
    convert h using 1
    · rfl
    · change I y = conj (u₁ y)*v₁ y+conj (u y)*v₂ y-(conj (u₂ y)*v y+conj (u₁ y)*v₁ y)
      dsimp only [I]
      ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hDer y)
    (hC.intervalIntegrable _ _)

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
