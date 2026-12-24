import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationComponents

/-! An isomorphism of original reduced curves lifts to their actual
normalizations in the coproduct of their generic stalks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

section Square

variable {D E X Y : Scheme.{0}}
  (f : D ⟶ X) [QuasiCompact f] [QuasiSeparated f]
  (g : E ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
  (a : D ≅ E) (b : X ≅ Y) (h : f ≫ b.hom = a.hom ≫ g)

private def liftNormalization :
    f.normalization ⟶ g.normalization :=
  f.normalizationDesc (a.hom ≫ g.toNormalization) (g.fromNormalization ≫ b.inv) (by
    rw [Category.assoc, g.toNormalization_fromNormalization_assoc, ← Category.assoc, ← h,
      Category.assoc, b.hom_inv_id, Category.comp_id])

private theorem liftNormalization_onSource :
    f.toNormalization ≫ liftNormalization f g a b h = a.hom ≫ g.toNormalization :=
  f.toNormalization_normalizationDesc _ _ _

private theorem liftNormalization_over :
    liftNormalization f g a b h ≫ g.fromNormalization = f.fromNormalization ≫ b.hom := by
  have h' : liftNormalization f g a b h ≫ (g.fromNormalization ≫ b.inv) =
      f.fromNormalization := f.normalizationDesc_comp _ _ _
  have h'' := congrArg (fun v => v ≫ b.hom) h'
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h''

omit [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] in
include h in
private theorem inverseSquare : g ≫ b.inv = a.inv ≫ f := by
  have h' := congrArg (fun v => a.inv ≫ v ≫ b.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using h'.symm

private theorem liftNormalization_comp
    (h' : g ≫ b.inv = a.inv ≫ f) :
    liftNormalization f g a b h ≫ liftNormalization g f a.symm b.symm h' =
      𝟙 f.normalization := by
  let u := liftNormalization f g a b h
  let v := liftNormalization g f a.symm b.symm h'
  have hu : f.toNormalization ≫ u = a.hom ≫ g.toNormalization :=
    liftNormalization_onSource f g a b h
  have hv : g.toNormalization ≫ v = a.inv ≫ f.toNormalization :=
    liftNormalization_onSource g f a.symm b.symm h'
  have hu' : u ≫ g.fromNormalization = f.fromNormalization ≫ b.hom :=
    liftNormalization_over f g a b h
  have hv' : v ≫ f.fromNormalization = g.fromNormalization ≫ b.inv :=
    liftNormalization_over g f a.symm b.symm h'
  apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
  · calc
      f.toNormalization ≫ (u ≫ v) = a.hom ≫ (g.toNormalization ≫ v) := by
        rw [← Category.assoc, hu, Category.assoc]
      _ = f.toNormalization ≫ 𝟙 _ := by
        rw [hv, Iso.hom_inv_id_assoc, Category.comp_id]
  · calc
      (u ≫ v) ≫ f.fromNormalization = (u ≫ g.fromNormalization) ≫ b.inv := by
        rw [Category.assoc, hv', ← Category.assoc]
      _ = f.fromNormalization := by
        rw [hu', Category.assoc, b.hom_inv_id, Category.comp_id]
  · exact Category.id_comp _

/-- A square of actual isomorphisms induces an isomorphism on the specified
relative normalizations. -/
def actualRelativeNormalizationIso_of_isoSquare :
    f.normalization ≅ g.normalization where
  hom := liftNormalization f g a b h
  inv := liftNormalization g f a.symm b.symm (inverseSquare f g a b h)
  hom_inv_id := liftNormalization_comp f g a b h (inverseSquare f g a b h)
  inv_hom_id := liftNormalization_comp g f a.symm b.symm (inverseSquare f g a b h) h

/-- The isomorphism on the specified relative normalizations is over the
original square on the targets. -/
theorem actualRelativeNormalizationIso_of_isoSquare_over :
    (actualRelativeNormalizationIso_of_isoSquare f g a b h).hom ≫ g.fromNormalization =
      f.fromNormalization ≫ b.hom :=
  liftNormalization_over f g a b h

end Square

section GenericStalk

variable {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
  (e : X ≅ Y)

omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] in
private def genericStalkSourceIso : (∐ actualGenericStalkSpec X) ≅ ∐ actualGenericStalkSpec Y := by
  let a := actualGenericStalkCoproductOpenMap e.hom
  let : IsIso a := (actualGenericStalkCoproductOpen_isPullback e.hom).isIso_snd_of_isIso
  exact asIso a

omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] in
private theorem genericStalkSourceIso_over :
    actualGenericStalkCoproductMap X ≫ e.hom =
      (genericStalkSourceIso e).hom ≫ actualGenericStalkCoproductMap Y :=
  (actualGenericStalkCoproductOpen_isPullback e.hom).w

/-- The original reduced schemes and their true generic stalk normalizations
are compared through the same isomorphism of original schemes. -/
def actualGenericStalkNormalizationIso_of_iso :
    (actualGenericStalkCoproductMap X).normalization ≅
      (actualGenericStalkCoproductMap Y).normalization :=
  actualRelativeNormalizationIso_of_isoSquare (actualGenericStalkCoproductMap X)
    (actualGenericStalkCoproductMap Y) (genericStalkSourceIso e) e (genericStalkSourceIso_over e)

/-- The lifted map commutes with the original finite normalization arrows. -/
theorem actualGenericStalkNormalizationIso_of_iso_over :
    (actualGenericStalkNormalizationIso_of_iso e).hom ≫
        (actualGenericStalkCoproductMap Y).fromNormalization =
      (actualGenericStalkCoproductMap X).fromNormalization ≫ e.hom :=
  actualRelativeNormalizationIso_of_isoSquare_over (actualGenericStalkCoproductMap X)
    (actualGenericStalkCoproductMap Y) (genericStalkSourceIso e) e (genericStalkSourceIso_over e)

end GenericStalk

section Components

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (a : X ≅ X)

/-- An original curve automorphism acts on the literal finite coproduct of the
original normalized components. -/
def actualNormalizedComponentCoproductIso_of_automorphism :
    actualReducedCurveComponentNormalization e ≅ actualReducedCurveComponentNormalization e :=
  (actualGenericStalkNormalization_componentsIso e q).symm ≪≫
    actualGenericStalkNormalizationIso_of_iso a ≪≫ actualGenericStalkNormalization_componentsIso e q

/-- The normalized component action is over the given original curve automorphism. -/
theorem actualNormalizedComponentCoproductIso_of_automorphism_over :
    (actualNormalizedComponentCoproductIso_of_automorphism e q a).hom ≫
        actualReducedCurveComponentNormalizationMap e =
      actualReducedCurveComponentNormalizationMap e ≫ a.hom := by
  let D := actualGenericStalkNormalization_componentsIso e q
  let b := actualGenericStalkNormalizationIso_of_iso a
  let v := actualReducedCurveComponentNormalizationMap e
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  have hD : D.hom ≫ v = f := actualGenericStalkNormalization_componentsIso_over e q
  have hb : b.hom ≫ f = f ≫ a.hom := actualGenericStalkNormalizationIso_of_iso_over a
  change (D.inv ≫ b.hom ≫ D.hom) ≫ v = v ≫ a.hom
  rw [Category.assoc, Category.assoc, hD, hb, ← hD, Category.assoc D.hom, Iso.inv_hom_id_assoc]

end Components

end WP.AlgebraicGeometry.MarkedCurves
