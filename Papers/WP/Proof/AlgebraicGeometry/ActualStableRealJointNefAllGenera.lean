import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG10
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidTen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefActualAtlas

/-! The all-genus estimate and its realization on the original intersection pairing. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials
open OnePointTop OnePointTop.Progression

namespace Cutting

theorem onepoint_estimates (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) : Valid P g :=
  valid_of_ten (genus10_valid P) g hg

theorem nef_on_realization {P : PsiTheory} (R : IntersectionRealization.{0} P)
    (g : ℕ) (hg : 2 ≤ g) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = R := by
  have ht : Nonempty (IntersectionRealization.{0} topologicalPsiTheory) := by
    rw [PsiTheory.eq_of_unique topologicalPsiTheory P]
    exact ⟨R⟩
  exact OnePoint.on_parent R hg (original_of_valid ht (onepoint_estimates _) P g hg)

theorem nef_iff_intersection :
    (∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) := by
  constructor
  · intro h
    obtain ⟨N⟩ := h topologicalPsiTheory 2 le_rfl
    exact ⟨N.realization⟩
  exact fun r => original_of_valid r (onepoint_estimates _)

theorem actual_nef_iff :
    (∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} topologicalPsiTheory g,
      OnJointAtlas N.realization.classes) ↔ HigherBoundary := by
  constructor
  · intro hn
    obtain ⟨N, hN⟩ := hn 2 le_rfl
    exact actual_intersection_iff.mp ⟨N.realization, hN⟩
  intro h g hg
  obtain ⟨R, hR⟩ := actual_intersection_iff.mpr h
  obtain ⟨N, hN⟩ := nef_on_realization R g hg
  exact ⟨N, by rw [hN]; exact hR⟩

theorem classical_and_common_nef (h : HigherBoundary) :
    (∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ∧
      ∀ g : ℕ, 2 ≤ g →
        ∃ N : OnePointNefRealization.{0} (actualPsiTheory (actual_boundary_from_three.mpr h)) g,
          N.realization = (commonGeometry h).toIntersectionRealization :=
  nef_of_ten h (genus10_valid _)

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
