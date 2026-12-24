import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Theorem 1.1 on the actual marked hyperbolic moduli spaces, with cusp volume
given by the geometric WP measure and coefficients from the same intersection theory. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open Cutting Leading

open WP.HigherOrder

theorem joint_absolute_expansion :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1),
            absoluteCoefficient jointTheory j g n /
              (2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient jointTheory j g n| ≤
          C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |measuredCusp g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient jointTheory j g n /
              (2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) :=
  common_expansion geometric_higher

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
