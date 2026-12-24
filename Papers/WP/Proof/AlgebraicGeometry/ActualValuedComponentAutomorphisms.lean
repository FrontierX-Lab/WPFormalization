import Papers.WP.Proof.AlgebraicGeometry.ActualValuedComponentNumericalStability

/-! Finite geometric stabilizers of prestable families with three special points per component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree


variable {S : Scheme.{0}} {g n : ℕ} (r : S ⟶ Spec (CommRingCat.of ℚ))
    (F : PointedPrestableFamily S g n)

include r in
theorem three_special_stable
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      ThreeSpecial (fibreMarks F y)) : HasFiniteGeometricAutomorphisms F := by
  intro K _ _ y
  let : CharZero K := actualPointedPrestableGeometricFibre_charZero y r
  let : IsReduced (pullback F.projection y) := actualPointedPrestableGeometricFibre_isReduced F y
  let : IsNoetherian (pullback F.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F y
  let T := F.geometricFibres K y
  let : IsProper (pullback.snd F.projection y) := T.proper
  obtain ⟨d, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F y
  have hs := actualPointedPrestableGeometricFibre_section F y
  exact finite_actualNumericallyStableNodalMarkedAutomorphisms (pullback.snd F.projection y)
    e (fibreMarks F y) hs T.nodal T.dimension.le
    (three_special_numerical _ e _ hs T.nodal T.dimension.le (h K y))

def from_three (r : S ⟶ Spec (CommRingCat.of ℚ))
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      ThreeSpecial (fibreMarks F y)) : StableMarkedCurveFamily S g n :=
  ⟨F, three_special_stable r F h⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree
