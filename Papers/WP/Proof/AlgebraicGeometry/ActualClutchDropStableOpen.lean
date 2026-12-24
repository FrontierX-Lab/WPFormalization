import Papers.WP.Proof.AlgebraicGeometry.ActualClutchGeometricIsoGlobal

/-! A contraction is an isomorphism after every base change into the stable open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {S T U X Y Z : Scheme.{0}} {g n : ℕ}
namespace Drop

variable {A : StableMarkedCurveFamily S g (n + 1)} (D : Drop A)

theorem isIsoOn (u : T ⟶ S) (h : ∀ x : T, Keeps A.prestable (u x)) :
    IsIso (fibreMap u D.c D.over_base) := by
  let p := A.prestable.projection
  let q := D.old.prestable.projection
  let i := fibreMap u D.c D.over_base
  let b := pullback.snd q u
  let _ : IsProper p := A.prestable.proper
  let _ : IsProper q := D.old.prestable.proper
  let _ : Flat p := A.prestable.flat
  let _ : LocallyOfFinitePresentation p := A.prestable.lfp
  have he : i ≫ b = pullback.snd p u := fibreMap_snd u D.c D.over_base
  let _ : IsProper (i ≫ b) := by rw [he]; infer_instance
  let _ : Flat (i ≫ b) := by rw [he]; infer_instance
  let _ : LocallyOfFinitePresentation (i ≫ b) := by rw [he]; infer_instance
  apply isIso_of_geometric_tests i b
  intro K _ _ y
  have H : IsoAt D.c q (y ≫ u) :=
    isoAt_of_pullback (fibreMap_pullback _ D.c D.over_base)
      (D.keeps K (y ≫ u) (h (y (IsLocalRing.closedPoint K))))
  exact H.change (IsPullback.of_hasPullback q u) (fibreMap_pullback u D.c D.over_base)

theorem isIso (h : ∀ x : S, Keeps A.prestable x) : IsIso D.c := by
  let _ : IsProper D.old.prestable.projection := D.old.prestable.proper
  let _ : IsProper (D.c ≫ D.old.prestable.projection) := D.over_base.symm ▸ A.prestable.proper
  let _ : Flat (D.c ≫ D.old.prestable.projection) := D.over_base.symm ▸ A.prestable.flat
  let _ : LocallyOfFinitePresentation (D.c ≫ D.old.prestable.projection) :=
    D.over_base.symm ▸ A.prestable.lfp
  exact isIso_of_geometric_tests D.c D.old.prestable.projection fun K _ _ y =>
    isoAt_of_pullback (fibreMap_pullback _ D.c D.over_base) (D.keeps K y (h _))

end Drop

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
