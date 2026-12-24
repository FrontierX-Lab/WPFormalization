import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiLowGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPositiveGeometry

/-! The actual signed numbers need only the primitive boundary comparison for DVV. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Analysis.DifferentialPolynomials WP.External

variable (b : Descendant.PrimitiveBoundary)

/-- Only the DVV field uses the primitive boundary input. -/
def actualPsiTheory : WP.PsiTheory where
  psi := geometricPsi
  vanish := geometricPsi_vanish
  symmetry := geometricPsi_symmetry
  base₀ := geometricPsi_base_zero
  base₁ := geometricPsi_base_one
  string := geometricPsi_string
  dilaton := geometricPsi_dilaton
  dvv := by
    rw [geometricPsi_compare topologicalPsiTheory b]
    exact topologicalPsiTheory.dvv

theorem actualPsiTheory_psi : (actualPsiTheory b).psi = geometricPsi := rfl

theorem actualPsiTheory_pure {g n : ℕ} (hs : WP.Stable g n) (d : Fin n → ℕ)
    (ht : ∑ i, d i = WP.dimension g n) :
    actualIntegral hs (@markedProduct n (Carrier hs) (ring hs) (marked hs) d) =
      WP.pure (actualPsiTheory b) g (List.ofFn d) :=
  (geometricPsi_reindexed_top hs d ht (List.Perm.refl _)).symm

variable (h : PositiveApproximation) (f : PositiveColumns)

theorem positiveTheory_eq_actual : positiveTheory h f b = actualPsiTheory b := rfl

def actualPsiIntersection : IntersectionRealization.{0} (actualPsiTheory b) :=
  positiveIntersection h f b (actualPsiTheory b)

def actualPsiGeometry : WeilPeterssonGeometry.{0,0} (actualPsiTheory b) :=
  positiveGeometry h f b (actualPsiTheory b)

theorem actualPsiGeometry_intersection :
    (actualPsiGeometry b h f).toIntersectionRealization = actualPsiIntersection b h f := rfl

theorem actualPsiGeometry_mixed {g n : ℕ} (hs : WP.Stable g n) (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral ((actualPsiGeometry b h f).classes g n) m d = actualMixed hs m d :=
  positive_mixed hs h f b (actualPsiTheory b) m d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
