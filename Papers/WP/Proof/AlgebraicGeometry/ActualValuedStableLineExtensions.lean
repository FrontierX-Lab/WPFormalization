import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeStable
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedBranchExtensions

/-! Stable extensions of labelled projective lines and of the branch target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

open WP.Geometry.Prestable RelativeP1 WP.AlgebraicGeometry.CurveGenus
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints

variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Algebra ℂ R]
    {I K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
local notation "B" => Spec (CommRingCat.of R)
local notation "η" => Spec.algebraMap R K

/-- Stable extension of at least two distinct finite points and infinity in any order.
There is no auxiliary extension of the fraction field. -/
theorem extend_stable_points [Finite I] [Nontrivial I] {n : ℕ} (e : Option I ≃ Fin n)
    (x : I → K) (hx : Function.Injective x) :
    ∃ (D : StableMarkedCurveFamily (B) 0 n) (u : projectiveLine K ⟶ D.prestable.curve),
      IsPullback u (lineStructureMorphism K) D.prestable.projection η ∧
      ∀ i, labelled x i ≫ u = η ≫ D.prestable.marks (e i) := by
  obtain ⟨y, D, u, hu, hw, hc, h01⟩ := extend_controlled R (AxisChart.parameter 0) x hx
  refine ⟨D.stable hc h01 e, u, hu, fun i => ?_⟩
  change labelled x i ≫ u = η ≫ D.marks (e.symm (e i))
  rw [e.symm_apply_apply, hw]

end WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover.Boundary

open WP.Geometry.Prestable

variable {K : Type} [Field K] [IsAlgClosed K] (B : Boundary K) (R : Type)
    [CommRing R] [IsDomain R] [ValuationRing R] [Algebra ℂ R] [Algebra R K] [IsFractionRing R K]
local notation "η" => Spec.algebraMap R K

/-- The full branch-labelled target extends as a stable family over the original
valuation ring, retaining the entire ordered generic family. -/
theorem stable_extension (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ (D : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 B.size)
      (u : (B.family y).prestable.curve ⟶ D.prestable.curve),
      IsPullback u (B.family y).prestable.projection D.prestable.projection η ∧
      ∀ i, (B.family y).prestable.marks i ≫ u = η ≫ D.prestable.marks i := by
  obtain ⟨I, hI, e, x, D, u, hu, hw, hc, h01⟩ := B.extension R y
  exact ⟨D.stable hc h01 e, u, hu, hw⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover.Boundary
