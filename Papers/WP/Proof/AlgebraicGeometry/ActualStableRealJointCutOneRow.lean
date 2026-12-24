import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointRemaining
import Papers.WP.Proof.External.Classical.ActualOnePointNefViaOneCurve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Only actual unshifted three-cycle cuts away from the two proven ranges are needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials


namespace Cutting

open WP.NefFoundations WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

theorem single_row_cuts :
    ∃ A : ℝ, 0 < A ∧
      (Descendant.PrimitiveBoundary →
      (∀ g k : ℕ, 3 ≤ g → 1 ≤ k → k + 1 < 3*g-2 → (g : ℝ) < A * (k : ℝ)^2 →
        OneCurveCycleCut ℂ (degreeAt (cohomologyData g 1)) k) →
      ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) := by
  obtain ⟨A, ha, h⟩ := remaining_iff
  refine ⟨A, ha, ?_⟩
  intro hb hc
  have he := PsiTheory.eq_of_unique (actualPsiTheory hb) topologicalPsiTheory
  apply h.mpr
  rw [← he]
  let R := geometricIntersection hb
  refine ⟨⟨R⟩, ?_⟩
  intro g k hg hk ht hw
  have hd : dimension g 1 = 3*g-2 := by unfold dimension; omega
  rw [← as_mixedJ R (k := k-1) (by omega) (by omega),
    ← as_mixedJ R (k := k+1) (by omega) (by omega), ← as_mixedJ R (k := k) (by omega) (by omega)]
  exact (hc g k hg hk ht hw).teissier

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
