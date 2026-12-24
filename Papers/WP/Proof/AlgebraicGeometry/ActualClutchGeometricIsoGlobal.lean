import Papers.WP.Proof.AlgebraicGeometry.ActualClutchGeometricIsoDescent

/-! Test arbitrary bases by restricting to the inverse images of their affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {S T U X Y Z : Scheme.{0}} {g n : ℕ}
theorem isIso_of_geometric_tests (f : X ⟶ Y) (q : Y ⟶ S)
    [IsProper (f ≫ q)] [IsProper q] [Flat (f ≫ q)] [LocallyOfFinitePresentation (f ≫ q)]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : pt K ⟶ S), IsoAt f q y) :
    IsIso f := by
  apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (S.affineCover.pullback₁ q)
  intro j
  let u := S.affineCover.f j
  let a := pullback.fst q u
  let b := pullback.snd q u
  let i := pullback.snd f a
  let H := IsPullback.of_hasPullback q u
  let L := (IsPullback.of_hasPullback f a).flip
  have P := (L.paste_horiz H.flip).flip
  let _ : IsProper (i ≫ b) := MorphismProperty.of_isPullback P inferInstance
  let _ : IsProper b := MorphismProperty.of_isPullback H inferInstance
  let _ : Flat (i ≫ b) := MorphismProperty.of_isPullback P inferInstance
  let _ : LocallyOfFinitePresentation (i ≫ b) := MorphismProperty.of_isPullback P inferInstance
  change IsIso i
  exact isIso_of_geometric_tests_spec i b fun K _ _ y => (h K (y ≫ u)).change H L

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
