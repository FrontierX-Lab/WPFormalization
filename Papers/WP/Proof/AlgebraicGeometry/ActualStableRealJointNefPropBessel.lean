import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselMoment

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

open WP.External WP.Analysis.DifferentialPolynomials

theorem bessel_bounds : KernelBounds Bessel.d :=
  ⟨Bessel.d_nonneg,Bessel.d_one_lower,Bessel.d_sum_bound⟩

theorem original_bessel
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (he : ∀ g : ℕ, 4 ≤ g → ∀ j, 1 ≤ j → j + 4 ≤ 3 * g - 2 →
      SmallError (row topologicalPsiTheory g) Bessel.d (3 * g - 2) j) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) :=
  original_of_error bessel_bounds R he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
