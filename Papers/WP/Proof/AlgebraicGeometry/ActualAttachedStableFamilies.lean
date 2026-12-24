import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedValuedPrestable
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGeometricGeneral

/-! Clutch two stable marked families over any valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

open WP.Geometry.Prestable

open Cutting

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {g d m l : ℕ}
local notation "S" => Spec (CommRingCat.of V)

/-- A stable family realizing clutching on the original valuation base, with the
ordered block of remaining sections and a pushout on every field fibre. -/
theorem stable_join (A : StableMarkedCurveFamily S g (m + 1))
    (B : StableMarkedCurveFamily S d (l + 1)) :
    ∃ (D : StableMarkedCurveFamily S (g + d) (m + l))
      (i : A.prestable.curve ⟶ D.prestable.curve) (j : B.prestable.curve ⟶ D.prestable.curve)
      (hi : i ≫ D.prestable.projection = A.prestable.projection)
      (hj : j ≫ D.prestable.projection = B.prestable.projection),
      D.prestable.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
        (fun t => B.prestable.marks t.castSucc ≫ j) ∧
      IsClosedImmersion i ∧ IsClosedImmersion j ∧
      IsPullback (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last l)) i j ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
        IsPushout (fibreMarks A.prestable y (Fin.last m)) (fibreMarks B.prestable y (Fin.last l))
          (fibreMap y i hi) (fibreMap y j hj) := by
  obtain ⟨D,i,j,hi',hj',hi,hj,hp,hc,hm⟩ := join A.prestable B.prestable
  let _ := D.reduced
  exact ⟨⟨D, stable_glue_general A B D i j hi hj hm hp hc⟩,i,j,hi,hj,hm,hi',hj',hp,hc,
    fun _ _ y => fibre_pushout A.prestable B.prestable i j hi hj hp hc y⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
