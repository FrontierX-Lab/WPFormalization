import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidTwo
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCommonApplication
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointInterior

/-! The finite range for Teissier on precisely the parent used for the volume theorem. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials WP.NefFoundations
open OnePointTop OnePointTop.Progression

namespace OnePoint

theorem on_parent {P : PsiTheory} (R : IntersectionRealization.{0} P) {g : ℕ} (hg : 2 ≤ g)
    (u : Nonempty (OnePointNefRealization.{0} P g)) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = R := by
  have h := (row_iff R hg).mp u
  rcases hg.eq_or_lt with rfl|hg
  · exact ⟨genusTwoRealization R,rfl⟩
  have hm : MixedMinors (dimension g 1) (degreeAt (R.classes g 1)) := by
    apply mixedMinors_of_adjacent
    intro k hk hd
    refine ⟨(degreeAt_pos R (by omega) (by omega)).le, degreeAt_pos R (by omega) hd.le, ?_⟩
    by_cases he : k + 1 < dimension g 1
    · exact h hg k hk he
    rw [show k = dimension g 1 - 1 by omega]
    exact (OnePointTop.kappa_psi R g hg.le).le
  exact ⟨{
    realization := R
    calculus := {
      Nef := twoClassCone ((R.classes g 1).kappa₁) ((R.classes g 1).psi 0)
      teissier := fun _ _ ha hb => teissier_of_degreeRow _ _ _ hm ha hb }
    psi_nef := ⟨0,1,le_rfl,zero_le_one,by simp⟩
    kappa_nef := ⟨1,0,zero_le_one,le_rfl,by simp⟩ },rfl⟩

end OnePoint

namespace Cutting

variable (h : HigherBoundary)
    (base : ∀ g, 3 ≤ g → g < 30 → Valid topologicalPsiTheory g)

include h base in
theorem classical_of_finite :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  apply original_of_finite_box
  · rw [PsiTheory.eq_of_unique topologicalPsiTheory
      (actualPsiTheory (actual_boundary_from_three.mpr h))]
    exact ⟨(commonGeometry h).toIntersectionRealization⟩
  intro g hg ht
  rcases hg.eq_or_lt with rfl|hs
  · exact two_valid _
  exact base g hs ht

include base in
theorem common_nef {g : ℕ} (hg : 2 ≤ g) :
    ∃ N : OnePointNefRealization.{0} (actualPsiTheory (actual_boundary_from_three.mpr h)) g,
      N.realization = (commonGeometry h).toIntersectionRealization :=
  OnePoint.on_parent _ hg (classical_of_finite h base _ g hg)

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
