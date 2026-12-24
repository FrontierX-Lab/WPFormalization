import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularUnchanged

/-! An unchanged contraction belongs to the open stable locus of the retained marks. -/


noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem keeps_of_iso (h : IsIso B.contract) :
    Keeps B.A.family.prestable (B.x o) := by
  let G := actualPrestableSelectedMarks Submersion.keep B.A.family
  have hv : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily G B.x) := by
    intro K _ _ y
    have hi : IsIso (fibreMap y B.contract B.over_base) :=
      MorphismProperty.of_isPullback (P := fun _ _ f => IsIso f)
        (fibreMap_pullback y B.contract B.over_base).flip h
    exact Trait.retained (A := B.source) (E := F) B.contract B.over_base B.marks y hi
  exact (PrestableLog.stable_iff G B.x).mp hv (Set.mem_range_self _)

theorem keeps_regular (hs : SmoothAt F.prestable.projection (B.point o))
    (h : ∀ t, B.point ≠ F.prestable.marks t) :
    Keeps B.A.family.prestable (B.x o) :=
  B.keeps_of_iso (B.unchanged_regular hs h)

end Lift

theorem keeps_open {S : Scheme.{0}} [IsLocallyNoetherian S] (r : S ⟶ k)
    (F : StableMarkedCurveFamily S g (n + 1)) (hr : 2 < 2 * g + n) :
    IsOpen {x | Keeps F.prestable x} :=
  PrestableLog.stability_open (actualPrestableSelectedMarks Submersion.keep F) r hr

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
