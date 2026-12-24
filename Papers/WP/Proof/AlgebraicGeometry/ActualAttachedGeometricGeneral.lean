import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGeneralStability


/-! Stability under attachment in arbitrary genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {g d m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open TopologicalSpace

variable {S : Scheme.{0}} {h : ℕ}

/-- Concatenation along the two last sections commutes with passage to fibres. -/
theorem fibre_marks_general (A : PointedPrestableFamily S g (m + 1))
    (B : PointedPrestableFamily S d (l + 1)) (D : PointedPrestableFamily S h (m + l))
    (i : A.curve ⟶ D.curve) (j : B.curve ⟶ D.curve)
    (hi : i ≫ D.projection = A.projection) (hj : j ≫ D.projection = B.projection)
    (hs : D.marks = Fin.addCases (fun t => A.marks t.castSucc ≫ i)
      (fun t => B.marks t.castSucc ≫ j)) (y : k ⟶ S) :
    fibreMarks D y = Fin.addCases
      (fun t => fibreMarks A y t.castSucc ≫ fibreMap y i hi)
      (fun t => fibreMarks B y t.castSucc ≫ fibreMap y j hj) := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    rw [Fin.addCases_left]
    apply pullback.hom_ext
    · rw [first_projection, Category.assoc, fibreMap_fst, first_projection_assoc, hs]
      simp only [Fin.addCases_left]
    rw [second_projection, Category.assoc, fibreMap_snd, second_projection]
  | right t =>
    rw [Fin.addCases_right]
    apply pullback.hom_ext
    · rw [first_projection, Category.assoc, fibreMap_fst, first_projection_assoc, hs]
      simp only [Fin.addCases_right]
    rw [second_projection, Category.assoc, fibreMap_snd, second_projection]

private theorem fibre_reduced_general {n : ℕ} (A : PointedPrestableFamily S g n)
    (y : k ⟶ S) : IsReduced (pullback A.projection y) := by
  let : GeometricallyReduced A.projection := A.reduced
  exact GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)

/-- On every geometric fibre we replace the attaching section by the intersection
with the opposite side, keeping the remaining marks in their given order. -/
theorem stable_glue_general (A : StableMarkedCurveFamily S g (m + 1))
    (B : StableMarkedCurveFamily S d (l + 1)) (D : PointedPrestableFamily S h (m + l))
    (i : A.prestable.curve ⟶ D.curve) (j : B.prestable.curve ⟶ D.curve)
    (hi : i ≫ D.projection = A.prestable.projection)
    (hj : j ≫ D.projection = B.prestable.projection)
    (hs : D.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
      (fun t => B.prestable.marks t.castSucc ≫ j))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hp : IsPullback (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ) : HasFiniteGeometricAutomorphisms D := by
  intro K _ _ y
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    fibre_cover A.prestable B.prestable i j hi hj hp hc y
  have := (D.geometricFibres K y).proper
  have := fibre_reduced_general A.prestable y
  have := fibre_reduced_general B.prestable y
  have := fibre_reduced_general D y
  have := A.stable K y
  have := B.stable K y
  rw [fibre_marks_general A.prestable B.prestable D i j hi hj hs y]
  exact finite_glue_general _ _ (A.prestable.geometricFibres K y) (B.prestable.geometricFibres K y)
    (fibreMap_snd y i hi) (fibreMap_snd y j hj) h₃ h₄
    (second_projection A.prestable y) (second_projection B.prestable y)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
