import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! A comparison of actual unit frames has an invertible coefficient in the
original ring of sections. Composition and restriction preserve this coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {U V W : X.Opens}

private abbrev openUnit (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

private abbrev openObject (h : V ≤ U) : Over U := Over.mk (homOfLE h)

private abbrev ringRestriction (h : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE h).op

def actualOpenUnitMapCoefficient (f : openUnit U ⟶ openUnit U) : Γ(X, U) :=
  f.val.app (op (openObject le_rfl)) (1 : Γ(X, U))

private theorem openUnitMap_at_top (f : openUnit U ⟶ openUnit U) (r : Γ(X, U)) :
    f.val.app (op (openObject le_rfl)) r = r * actualOpenUnitMapCoefficient f := by
  let a := f.val.app (op (openObject (le_rfl : U ≤ U)))
  change a.hom r = r * actualOpenUnitMapCoefficient f
  have ha := a.hom.map_smul r (1 : Γ(X, U))
  change a.hom (r * (1 : Γ(X, U)) : Γ(X, U)) = r * actualOpenUnitMapCoefficient f at ha
  simpa only [mul_one] using ha

/-- Evaluation on the smaller original open is multiplication by the
restriction of the coefficient. -/
theorem actualOpenUnitMap_value (f : openUnit U ⟶ openUnit U) (h : V ≤ U) (r : Γ(X, V)) :
    f.val.app (op (openObject h)) r = r * ringRestriction h (actualOpenUnitMapCoefficient f) := by
  let k : openObject h ⟶ openObject (le_rfl : U ≤ U) := Over.homMk (homOfLE h)
  have hk := PresheafOfModules.naturality_apply f.val k.op (1 : Γ(X, U))
  change f.val.app (op (openObject h)) (ringRestriction h 1) =
    ringRestriction h (actualOpenUnitMapCoefficient f) at hk
  rw [map_one] at hk
  let a := f.val.app (op (openObject h))
  change a.hom r = r * _
  calc
    a.hom r = r * (show Γ(X, V) from a.hom (1 : Γ(X, V))) := by
      have ha := a.hom.map_smul r (1 : Γ(X, V))
      change a.hom (r * (1 : Γ(X, V)) : Γ(X, V)) = r * (show Γ(X, V) from a.hom (1 : Γ(X, V))) at ha
      simpa only [mul_one] using ha
    _ = _ := by rw [show a.hom (1 : Γ(X, V)) = _ from hk]

private theorem openUnitMapCoefficient_comp (f g : openUnit U ⟶ openUnit U) :
    actualOpenUnitMapCoefficient (f ≫ g) =
      actualOpenUnitMapCoefficient f * actualOpenUnitMapCoefficient g := by
  change g.val.app (op (openObject le_rfl)) (actualOpenUnitMapCoefficient f) = _
  exact openUnitMap_at_top g _

/-- An invertible map of the actual unit sheaf gives an invertible section
on the same original open. -/
def actualOpenUnitIsoCoefficient (e : openUnit U ≅ openUnit U) : Γ(X, U)ˣ where
  val := actualOpenUnitMapCoefficient e.hom
  inv := actualOpenUnitMapCoefficient e.inv
  val_inv := by rw [← openUnitMapCoefficient_comp, Iso.hom_inv_id]; rfl
  inv_val := by rw [← openUnitMapCoefficient_comp, Iso.inv_hom_id]; rfl

@[simp] theorem actualOpenUnitIsoCoefficient_refl :
    actualOpenUnitIsoCoefficient (Iso.refl (openUnit U)) = 1 := by
  apply Units.ext
  rfl

theorem actualOpenUnitIsoCoefficient_comp (e f : openUnit U ≅ openUnit U) :
    actualOpenUnitIsoCoefficient (e ≪≫ f) =
      actualOpenUnitIsoCoefficient e * actualOpenUnitIsoCoefficient f := by
  apply Units.ext
  exact openUnitMapCoefficient_comp e.hom f.hom

/-- Restrict an actual unit comparison to the genuine smaller open. -/
def actualOpenUnitIso_restrict (h : V ≤ U) (e : openUnit U ≅ openUnit U) :
    openUnit V ≅ openUnit V :=
  let c := SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)
  c.symm ≪≫ (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).mapIso e ≪≫ c

theorem actualOpenUnitIsoCoefficient_restrict (h : V ≤ U) (e : openUnit U ≅ openUnit U) :
    (actualOpenUnitIsoCoefficient (actualOpenUnitIso_restrict h e) : Γ(X, V)) =
      ringRestriction h (actualOpenUnitIsoCoefficient e : Γ(X, U)) := by
  change e.hom.val.app (op (openObject h)) (1 : Γ(X, V)) = _
  rw [actualOpenUnitMap_value e.hom h, one_mul]
  rfl

/-- Pairwise comparison of actual unit frames produces the literal Zariski
cocycle wherever the original comparisons compose. -/
theorem actualOpenUnitIsoCoefficient_cocycle {Z : X.Opens}
    (a : openUnit U ≅ openUnit U) (b : openUnit V ≅ openUnit V)
    (c : openUnit W ≅ openUnit W) (ha : Z ≤ U) (hb : Z ≤ V) (hc : Z ≤ W)
    (h : actualOpenUnitIso_restrict ha a ≪≫ actualOpenUnitIso_restrict hb b =
      actualOpenUnitIso_restrict hc c) :
    ringRestriction ha (actualOpenUnitIsoCoefficient a : Γ(X, U)) *
        ringRestriction hb (actualOpenUnitIsoCoefficient b : Γ(X, V)) =
      ringRestriction hc (actualOpenUnitIsoCoefficient c : Γ(X, W)) := by
  rw [← actualOpenUnitIsoCoefficient_restrict ha, ← actualOpenUnitIsoCoefficient_restrict hb,
    ← actualOpenUnitIsoCoefficient_restrict hc, ← Units.val_mul,
    ← actualOpenUnitIsoCoefficient_comp, h]

/-- Transport an actual restriction along the original open immersion to its
literal `Over` restriction. The unit is normalized by the original ring map. -/
def actualOpenFrame_ofScheme {M : X.Modules}
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    M.over U ≅ openUnit U :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e ≪≫
      (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf)).symm)

/-- Restrict a chosen frame of the actual module to its actual smaller open. -/
def actualOpenFrame_restrict {M : X.Modules} (h : V ≤ U) (e : M.over U ≅ openUnit U) :
    M.over V ≅ openUnit V :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).mapIso e ≪≫
    SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)

/-- Passing between two actual frames of the same module commutes with
restriction to every original subopen. -/
theorem actualOpenFrame_comp_restrict {M : X.Modules} (h : V ≤ U)
    (a b : M.over U ≅ openUnit U) :
    (actualOpenFrame_restrict h a).symm ≪≫ actualOpenFrame_restrict h b =
      actualOpenUnitIso_restrict h (a.symm ≪≫ b) := by
  ext1
  simp [actualOpenFrame_restrict, actualOpenUnitIso_restrict]

/-- Express an actual line comparison in the selected unit frames on the
same genuine open. -/
def actualOpenFramedComparison {M N : SheafOfModules (X.ringCatSheaf.over U)}
    (a : M ≅ openUnit U) (b : N ≅ openUnit U) (e : M ≅ N) : openUnit U ≅ openUnit U :=
  a.symm ≪≫ e ≪≫ b

@[simp] theorem actualOpenFramedComparison_refl {M : SheafOfModules (X.ringCatSheaf.over U)}
    (a : M ≅ openUnit U) : actualOpenFramedComparison a a (Iso.refl M) = Iso.refl _ := by
  simp [actualOpenFramedComparison]

theorem actualOpenFramedComparison_comp {M N P : SheafOfModules (X.ringCatSheaf.over U)}
    (a : M ≅ openUnit U) (b : N ≅ openUnit U) (c : P ≅ openUnit U)
    (e : M ≅ N) (f : N ≅ P) :
    actualOpenFramedComparison a b e ≪≫ actualOpenFramedComparison b c f =
      actualOpenFramedComparison a c (e ≪≫ f) := by
  ext1
  simp [actualOpenFramedComparison]

/-- Represent a comparison of actual lines on the original open scheme
as a comparison of the actual restrictions of the original unit sheaf. -/
def actualSchemeUnitIso_over
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) : openUnit U ≅ openUnit U :=
  let M := SheafOfModules.unit X.ringCatSheaf
  let c := (Scheme.Modules.overFunctorEquiv U).app M ≪≫
    Scheme.Modules.restrictUnitIso U.ι
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso (c ≪≫ e ≪≫ c.symm)

@[simp] theorem actualSchemeUnitIso_over_refl :
    actualSchemeUnitIso_over (Iso.refl (SheafOfModules.unit U.toScheme.ringCatSheaf)) =
      Iso.refl _ := by
  apply Iso.ext
  apply (Scheme.Modules.overEquiv U).functor.map_injective
  simp [actualSchemeUnitIso_over]

theorem actualSchemeUnitIso_over_comp
    (e f : SheafOfModules.unit U.toScheme.ringCatSheaf ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) :
    actualSchemeUnitIso_over (e ≪≫ f) =
      actualSchemeUnitIso_over e ≪≫ actualSchemeUnitIso_over f := by
  apply Iso.ext
  apply (Scheme.Modules.overEquiv U).functor.map_injective
  simp [actualSchemeUnitIso_over]

end WP.AlgebraicGeometry
