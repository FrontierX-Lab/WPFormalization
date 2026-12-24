import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointGenusTwo
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFromThree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Use the genus-two calculation on the same geometry, including the original estimates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

theorem recoverBoundary (h : HigherBoundary) (w : CuspReadings) : Descendant.PrimitiveBoundary :=
  (boundary_from_three w).mpr h

variable (h : HigherBoundary) (w : CuspReadings)

def cuspGeometry : WeilPeterssonGeometry.{0,0} (actualPsiTheory (recoverBoundary h w)) :=
  zeroGeometry (recoverBoundary h w) w

theorem cuspGeometry_identifier :
    (cuspGeometry h w).toIntersectionRealization = geometricIntersection (recoverBoundary h w) ∧
    (cuspGeometry h w).classes = cohomologyData ∧
    cuspVolume (cuspGeometry h w) = measuredCusp ∧
    ∀ (g n : ℕ) (hs : Stable g n), HasCuffClass hs ((cuspGeometry h w).classes g n) :=
  ⟨rfl, rfl, rfl, fun _ _ => zero_wp (recoverBoundary h w) w⟩

theorem nef_from_three (cuts : ∀ g : ℕ, ∀ _hg : 3 ≤ g, SurfaceCuts g (by omega))
    {g : ℕ} (hg : 2 ≤ g) :
    ∃ N : OnePointNefRealization.{0} (actualPsiTheory (recoverBoundary h w)) g,
      N.realization = (cuspGeometry h w).toIntersectionRealization := by
  rcases hg.eq_or_lt with rfl|hg
  · exact ⟨OnePoint.genusTwoRealization (geometricIntersection (recoverBoundary h w)), rfl⟩
  exact ⟨geometricNef (recoverBoundary h w) (by omega) (cuts g hg), rfl⟩

include h w in
theorem classical_from_three (cuts : ∀ g : ℕ, ∀ _hg : 3 ≤ g, SurfaceCuts g (by omega))
    (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) : Nonempty (OnePointNefRealization.{0} P g) := by
  rw [PsiTheory.eq_of_unique P (actualPsiTheory (recoverBoundary h w))]
  exact ⟨(nef_from_three h w cuts hg).choose⟩

open WP.HigherOrder

theorem measured_expansion_from_three :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1),
            absoluteCoefficient (actualPsiTheory (recoverBoundary h w)) j g n / (2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient (actualPsiTheory (recoverBoundary h w)) j g n| ≤
          C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |measuredCusp g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient (actualPsiTheory (recoverBoundary h w)) j g n / (2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) := by
  exact original_measured (recoverBoundary h w) w

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
