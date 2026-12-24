import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGluing

/-! The joined family over a valuation ring is proper, flat and finitely presented. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

namespace Gluing

variable {r : Z ⟶ S} (D : Gluing p q a b r i j)

include D in
theorem cartesian : IsPullback a b i j := by
  have H := intersection D.square D.sec_a D.sec_b D.ll D.lr D.rr D.rl
  apply IsPullback.mk' ((cancel_mono D.inc).mp (by rw [Category.assoc, Category.assoc, H.w]))
  · intro A l t hl ht
    apply H.hom_ext
    · exact hl
    · exact ht
  · intro A l t e
    have h : l ≫ i ≫ D.inc = t ≫ j ≫ D.inc := by rw [← Category.assoc, e, Category.assoc]
    exact ⟨H.lift l t h, H.lift_fst _ _ _, H.lift_snd _ _ _⟩

theorem ambientProper [IsProper p] [IsProper q] : IsProper (D.left ≫ p) := by
  let _ : IsProper D.left := MorphismProperty.of_isPullback D.square.flip
    (inferInstance : IsProper q)
  infer_instance

include D in
theorem proper [IsProper p] [IsProper q] : IsProper r := by
  let _ := D.ambientProper
  rw [← D.base]
  infer_instance

include D in
theorem lfp [IsAffine S] [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q] :
    LocallyOfFinitePresentation r := by
  let _ := D.first
  let _ := D.second
  let _ : LocallyOfFinitePresentation D.left :=
    MorphismProperty.of_isPullback D.square.flip (inferInstance : LocallyOfFinitePresentation q)
  let _ : LocallyOfFinitePresentation ((i ≫ D.inc) ≫ D.left ≫ p) := by
    rw [Category.assoc, D.base, D.over_i]
    infer_instance
  let _ : LocallyOfFinitePresentation ((j ≫ D.inc) ≫ D.left ≫ p) := by
    rw [Category.assoc, D.base, D.over_j]
    infer_instance
  rw [← D.base]
  exact presentation _ _ _ _ D.equation

variable {R : Type} [CommRing R] [IsLocalRing R]
    {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
    {a : Spec (CommRingCat.of R) ⟶ X} {b : Spec (CommRingCat.of R) ⟶ Y}
    {r : Z ⟶ Spec (CommRingCat.of R)} (E : Gluing p q a b r i j)

include E in
theorem exact_union : i.ker ⊓ j.ker = ⊥ := by
  let _ := E.first
  let _ := E.second
  apply joint i j E.inc
  exact E.equation.trans (crossing E.square E.sec_a E.sec_b E.ll E.lr E.rr E.rl).symm

include E in
theorem covers : Set.range i ∪ Set.range j = Set.univ := by
  let _ := E.first
  let _ := E.second
  exact cover E.exact_union

include E in
theorem isReduced [IsReduced X] [IsReduced Y] : IsReduced Z := by
  let _ := E.first
  let _ := E.second
  exact reduced E.exact_union

omit [IsLocalRing R] in
include E in
theorem isFlat [IsDomain R] [ValuationRing R] [Flat p] [Flat q] : Flat r := by
  let _ := E.first
  let _ := E.second
  let _ : Flat (i ≫ r) := E.over_i.symm ▸ (inferInstance : Flat p)
  let _ : Flat (j ≫ r) := E.over_j.symm ▸ (inferInstance : Flat q)
  exact flat r i j E.exact_union

end Gluing

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
