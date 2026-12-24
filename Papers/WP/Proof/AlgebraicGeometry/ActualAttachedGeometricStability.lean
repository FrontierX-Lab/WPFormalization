import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableAtNode
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRationalFamily

/-! Lifting a marked pushout to a family over the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


variable {S : Scheme.{0}}

private theorem fibre_reduced {n : ℕ} (A : PointedPrestableFamily S 0 n)
    (y : k ⟶ S) : IsReduced (pullback A.projection y) := by
  let : GeometricallyReduced A.projection := A.reduced
  exact GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)

/-- On every geometric fibre we replace the attaching section by the intersection
with the opposite side, keeping the remaining marks in their given order. -/
theorem stable_glue (A : StableMarkedCurveFamily S 0 (m + 1))
    (B : StableMarkedCurveFamily S 0 (l + 1)) (D : PointedPrestableFamily S 0 (m + l))
    (i : A.prestable.curve ⟶ D.curve) (j : B.prestable.curve ⟶ D.curve)
    (hi : i ≫ D.projection = A.prestable.projection)
    (hj : j ≫ D.projection = B.prestable.projection)
    (hs : D.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
      (fun t => B.prestable.marks t.castSucc ≫ j))
    (hf : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      IsClosedImmersion (fibreMap y i hi) ∧ IsClosedImmersion (fibreMap y j hj) ∧
      IsPullback (fibreMarks A.prestable y (Fin.last m))
        (fibreMarks B.prestable y (Fin.last l)) (fibreMap y i hi) (fibreMap y j hj) ∧
      Set.range (fibreMap y i hi) ∪ Set.range (fibreMap y j hj) = Set.univ) :
    HasFiniteGeometricAutomorphisms D := by
  intro K _ _ y
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf K y
  have := fibre_reduced A.prestable y
  have := fibre_reduced B.prestable y
  have := fibre_reduced D y
  have := A.stable K y
  have := B.stable K y
  rw [fibre_marks_add A.prestable B.prestable D i j hi hj hs y]
  exact finite_glue _ _ (A.prestable.geometricFibres K y) (B.prestable.geometricFibres K y)
    (D.geometricFibres K y) (fibreMap_snd y i hi) (fibreMap_snd y j hj) h₃ h₄
    (fibreMarks_second A.prestable y) (fibreMarks_second B.prestable y)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
