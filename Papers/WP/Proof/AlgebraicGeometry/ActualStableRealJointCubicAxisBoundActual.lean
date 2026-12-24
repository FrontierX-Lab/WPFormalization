import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundLayer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFifth

/-! Recover the original geometric DVV identity from the bounded positive axes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic

theorem geometric_agreement (hf : mixedGap topologicalPsiTheory 5 [1, 1] 12 = 0)
    (h : ∀ g : ℕ, 6 ≤ g → Tests g) : geometricPsi = topologicalPsiTheory.psi := by
  funext g d
  by_cases hg : 6 ≤ g
  · exact agree (by omega) (h g hg) d
  by_cases he : g = 5
  · subst g
    exact FifthAxis.agreement hf d
  exact congrFun (geometric_psi_through_four (by omega)) d

theorem geometric_dvv_iff_axes :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
    mixedGap topologicalPsiTheory 5 [1, 1] 12 = 0 ∧ ∀ g : ℕ, 6 ≤ g → Tests g := by
  constructor
  · intro h
    refine ⟨(geometric_dvv_iff_six.mp h).1,?_⟩
    have hb := higher_iff_from_five.mpr (actual_dvv_iff_from_five.mp h)
    have he := geometricPsi_compare topologicalPsiTheory (actual_boundary_from_three.mpr hb)
    intro g _ p n _ _ _ _
    simp [mixedGap,signed,defect,he]
  rintro ⟨hf,h⟩
  rw [geometric_agreement hf h]
  exact topologicalPsiTheory.dvv

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
