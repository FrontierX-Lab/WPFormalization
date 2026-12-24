import Papers.WP.Proof.AlgebraicGeometry.ActualComplexGenericSmoothLocus
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Detecting a dense complement using only complex points of the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (q : Y ⟶ X) [LocallyOfFinitePresentation q]


variable [LocallyOfFiniteType p]

theorem dense_of_complex (h : ∀ y : pt ℂ ⟶ Y, y ≫ q ≫ p = 𝟙 _ →
    y (IsLocalRing.closedPoint ℂ) ∉ q.smoothLocus) :
    Dense (Set.range q)ᶜ := by
  apply dense_complement p q
  intro hq
  let _ : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (q ≫ p)
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints hq q.smoothLocus.isOpen.isLocallyClosed
  apply h (pointOfClosedPoint (q ≫ p) z hc) (pointOfClosedPoint_comp _ _ _)
  rw [pointOfClosedPoint_apply]
  exact hz

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity
