import Papers.WP.Proof.AlgebraicGeometry.ActualClutchGeometricIsoTest

/-! Descend an isomorphism over the algebraic closure and test proper families on affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {S T U X Y Z : Scheme.{0}} {g n : ℕ}
theorem IsoAt.descend {f : X ⟶ Y} {q : Y ⟶ S} {K : Type} [Field K]
    (y : pt K ⟶ S)
    (h : IsoAt f q (Spec.algebraMap K (AlgebraicClosure K) ≫ y)) : IsoAt f q y := by
  let v := Spec.algebraMap K (AlgebraicClosure K)
  let P : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hv : P v :=
    ⟨⟨⟨fun x => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ x⟩⟩,inferInstance⟩,inferInstance⟩
  have hp : P (pullback.fst (pullback.snd q y) v) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (pullback.snd q y) v).flip hv
  have H := h.change (IsPullback.of_hasPullback q y)
    (IsPullback.of_hasPullback (pullback.fst q y) f)
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme)
    (IsPullback.of_hasPullback _ _) hp H

theorem isIso_of_geometric_tests_spec {R : Type} [CommRing R]
    (f : X ⟶ Y) (q : Y ⟶ pt R) [IsProper (f ≫ q)] [IsProper q] [Flat (f ≫ q)]
    [LocallyOfFinitePresentation (f ≫ q)]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : pt K ⟶ pt R), IsoAt f q y) :
    IsIso f := by
  apply actualProperRelativeMap_isIso_of_fibreIsos f q
  intro x
  let y := (pt R).fromSpecResidueField x
  have H : IsoAt f q y := IsoAt.descend y (h _ _)
  rw [← actualBaseChangedRelativeMap_fromSpecResidueField]
  exact H.apply (IsPullback.of_hasPullback _ _) (isPullback_actualBaseChangedRelativeMap f q y)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
