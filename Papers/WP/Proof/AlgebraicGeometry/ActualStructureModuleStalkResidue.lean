import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.ResidueField

/-! A structural pushforward germ can be evaluated at each actual
point of its fibre. For a germ from the base this is its original
base residue mapped to the residue field of that point. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "AbF" => forget₂ CommRingCat.{0} RingCat.{0} ⋙
  forget₂ RingCat.{0} AddCommGrpCat.{0}

abbrev structuralAdditivePresheaf (X : Scheme.{0}) : TopCat.Presheaf AddCommGrpCat.{0} X :=
  X.presheaf ⋙ AbF

def structuralAdditiveStalkIso (X : Scheme.{0}) (x : ↥X) :
    (AbF).obj (X.presheaf.stalk x) ≅ (structuralAdditivePresheaf X).stalk x :=
  preservesColimitIso AbF ((OpenNhds.inclusion x).op ⋙ X.presheaf)

@[reassoc] theorem structuralAdditiveStalkIso_germ_inv (X : Scheme.{0}) (U : X.Opens)
    (x : ↥X) (hx : x ∈ U) :
    (structuralAdditivePresheaf X).germ U x hx ≫ (structuralAdditiveStalkIso X x).inv =
      (AbF).map (X.presheaf.germ U x hx) :=
  ι_preservesColimitIso_inv AbF ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U,hx⟩)

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

abbrev structuralPushforwardAdditivePresheaf : TopCat.Presheaf AddCommGrpCat.{0} Y :=
  (Scheme.Modules.toPresheaf Y).obj ((Scheme.Modules.pushforward f).obj
    (SheafOfModules.unit X.ringCatSheaf))

def structuralPushforwardResidue (x : ↥X) :
    (structuralPushforwardAdditivePresheaf f).stalk (f x) ⟶ (AbF).obj (X.residueField x) :=
  TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} f.base (structuralAdditivePresheaf X) x ≫
    (structuralAdditiveStalkIso X x).inv ≫ (AbF).map (X.residue x)

@[reassoc] theorem structuralPushforwardResidue_germ (U : Y.Opens) (x : ↥X) (hx : f x ∈ U) :
    (structuralPushforwardAdditivePresheaf f).germ U (f x) hx ≫
      structuralPushforwardResidue f x =
      (AbF).map (X.evaluation (f ⁻¹ᵁ U) x hx) := by
  change ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f.base).obj
      (structuralAdditivePresheaf X)).germ U (f.base x) hx ≫ _ = _
  rw [structuralPushforwardResidue, TopCat.Presheaf.stalkPushforward_germ_assoc,
    structuralAdditiveStalkIso_germ_inv_assoc]
  change (AbF).map (X.presheaf.germ (f ⁻¹ᵁ U) x hx) ≫ (AbF).map (X.residue x) =
    (AbF).map (X.presheaf.germ (f ⁻¹ᵁ U) x hx ≫ X.residue x)
  exact ((AbF).map_comp _ _).symm

abbrev structuralPushforwardAdditiveUnit :
    structuralAdditivePresheaf Y ⟶ structuralPushforwardAdditivePresheaf f :=
  (Scheme.Modules.toPresheaf Y).map
    (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)

/-- The residue of the original base section is the same input for
every component branch. -/
@[reassoc] theorem structuralPushforwardResidue_stalkMap_unit (x : ↥X) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x)).map
      (structuralPushforwardAdditiveUnit f) ≫ structuralPushforwardResidue f x =
      (structuralAdditiveStalkIso Y (f x)).inv ≫
        (AbF).map (Y.residue (f x)) ≫ (AbF).map (f.residueFieldMap x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hx
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, structuralPushforwardResidue_germ,
    structuralAdditiveStalkIso_germ_inv_assoc]
  change (AbF).map (f.app U) ≫ (AbF).map (X.evaluation (f ⁻¹ᵁ U) x hx) =
    (AbF).map (Y.presheaf.germ U (f x) hx) ≫ (AbF).map (Y.residue (f x)) ≫ _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (AbF).map (Scheme.evaluation_naturality f x hx).symm

end WP.AlgebraicGeometry.MarkedCurves
