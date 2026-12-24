import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreFinite
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The pullback of an actual comparison over a scheme, and restriction to an
original target open, agree by the literal pullback universal properties. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {X Y S T : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ S) (u : T ⟶ S)

/-- The original map over the actual pullbacks along a given base morphism. -/
def actualBaseChangedRelativeMap : pullback (f ≫ q) u ⟶ pullback q u :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem actualBaseChangedRelativeMap_fst :
    actualBaseChangedRelativeMap f q u ≫ pullback.fst q u = pullback.fst _ _ ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actualBaseChangedRelativeMap_snd :
    actualBaseChangedRelativeMap f q u ≫ pullback.snd q u = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The comparison map is the pullback of the original morphism along the lifted target. -/
theorem isPullback_actualBaseChangedRelativeMap :
    IsPullback (actualBaseChangedRelativeMap f q u) (pullback.fst (f ≫ q) u)
      (pullback.fst q u) f := by
  have h : IsPullback (actualBaseChangedRelativeMap f q u ≫ pullback.snd q u)
      (pullback.fst (f ≫ q) u) u (f ≫ q) := by
    simpa only [actualBaseChangedRelativeMap_snd] using
      (IsPullback.of_hasPullback (f ≫ q) u).flip
  exact h.of_right (actualBaseChangedRelativeMap_fst f q u)
    (IsPullback.of_hasPullback q u).flip

/-- Base change of a restriction to an actual target open is the same pullback of the
base-changed comparison. In particular an isomorphism stays an isomorphism. -/
theorem isIso_actualBaseChangedRelativeMap_morphismRestrict (U : Y.Opens)
    (h : IsIso (actualBaseChangedRelativeMap f q u)) :
    IsIso (actualBaseChangedRelativeMap (f ∣_ U) (U.ι ≫ q) u) := by
  let fU := f ∣_ U
  let qU := U.ι ≫ q
  let iX := (f ⁻¹ᵁ U).ι
  let iY := U.ι
  let jX := pullback.map (fU ≫ qU) u (f ≫ q) u iX (𝟙 _) (𝟙 _)
    (by simp [fU, qU, iX, ← morphismRestrict_ι_assoc]) (by simp)
  let jY := pullback.map qU u q u iY (𝟙 _) (𝟙 _) (by simp [qU, iY]) (by simp)
  let a := actualBaseChangedRelativeMap fU qU u
  let b := actualBaseChangedRelativeMap f q u
  have hp := (isPullback_actualBaseChangedRelativeMap fU qU u).paste_vert
    (isPullback_morphismRestrict f U)
  have hp' : IsPullback a (jX ≫ pullback.fst _ _) (jY ≫ pullback.fst _ _) f := by
    simpa [a, jX, jY, pullback.map, iX, iY] using hp
  have hw : a ≫ jY = jX ≫ b := by
    apply pullback.hom_ext
    · simp [a, b, jX, jY, pullback.map, fU, iX, iY, -morphismRestrict_ι_assoc]
    · simp [a, b, jX, jY, pullback.map]
  have hsq : IsPullback a jX jY b := hp'.of_bot hw
    (isPullback_actualBaseChangedRelativeMap f q u)
  exact hsq.isIso_fst_of_isIso h

open scoped AlgebraicGeometry in
/-- On the actual residue scheme the general base-changed comparison has the original
relative fibre comparison as its exact map. -/
theorem actualBaseChangedRelativeMap_fromSpecResidueField (s : S) :
    actualBaseChangedRelativeMap f q (S.fromSpecResidueField s) =
      actualRelativeFibreMap f (rfl : f ≫ q = f ≫ q) s := rfl

end WP.AlgebraicGeometry
