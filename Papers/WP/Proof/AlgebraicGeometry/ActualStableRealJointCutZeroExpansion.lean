import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroRealization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Specialize the original theorem on a single cusp realization and preserve both errors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open WP.HigherOrder

theorem original_measured (b : Descendant.PrimitiveBoundary) (w : CuspReadings) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1),
            absoluteCoefficient (actualPsiTheory b) j g n / (2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient (actualPsiTheory b) j g n| ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |measuredCusp g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient (actualPsiTheory b) j g n / (2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) := by
  exact WP.V5.Task2.HigherOrder.absolute_expansion (actualPsiTheory b) (zeroGeometry b w)

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
