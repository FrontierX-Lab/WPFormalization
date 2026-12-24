import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Canonical pullback of an associated module along a map of affine schemes. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {A B : CommRingCat.{u}} (f : A ⟶ B)

/-- Global sections of the actual affine pushforward carry the original
restriction of scalars. -/
def affinePushforwardGlobalSectionsIso :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := A) ≅
      moduleSpecΓFunctor (R := B) ⋙ ModuleCat.restrictScalars f.hom := by
  let ev : TopCat.Sheaf (ModuleCat A) (Spec A) ⥤ ModuleCat A :=
    TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)
  exact Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso f) ev

/-- Pull back the associated sheaf using the actual scheme module functor.
The result is the associated sheaf of the ordinary extension of scalars. -/
def affineAssociatedModuleBaseChangeIso :
    tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor B := by
  let adj := (tilde.adjunction (R := A)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))
  exact Adjunction.leftAdjointUniq (adj.ofNatIsoRight (affinePushforwardGlobalSectionsIso f))
    ((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := B)))

end WP.AlgebraicGeometry.MarkedCurves
