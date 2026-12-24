import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Topology.Sheaves.Abelian

/-! Additive realization of exact sequences of actual scheme modules.
The colimit comparison uses the module-sheafification comparison to
ordinary sheafification, as in the finite-colimit proof of Alper's
StacksAndModuli project. Its dependencies here are the pinned Mathlib. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

instance (priority := 50) schemeModuleToAb_preservesZeroMorphisms (X : Scheme.{0}) :
    (SheafOfModules.toSheaf.{0} X.ringCatSheaf).PreservesZeroMorphisms where
  map_zero := by intros; rfl

theorem schemeModuleUnderlyingAb_preservesFiniteColimits (X : Scheme.{0}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{0} X.ringCatSheaf) := by
  let R : SheafOfModules.{0} X.ringCatSheaf ⥤ PresheafOfModules.{0} X.ringCatSheaf.obj :=
    SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let L : PresheafOfModules.{0} X.ringCatSheaf.obj ⥤ SheafOfModules.{0} X.ringCatSheaf :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let A : L ⊣ R := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let F := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  let : PreservesFiniteColimits (L ⋙ F) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 X.ringCatSheaf.obj)).symm
  let : L.IsLeftAdjoint := ⟨_, ⟨A⟩⟩
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  let t := colimit.cocone (K ⋙ R)
  let e₀ : R ⋙ L ≅ 𝟭 (SheafOfModules.{0} X.ringCatSheaf) := asIso A.counit
  let e : (K ⋙ R) ⋙ L ≅ K :=
    Functor.associator K R L ≪≫ Functor.isoWhiskerLeft K e₀ ≪≫ K.rightUnitor
  let tK := (Cocone.precompose e.inv).obj (L.mapCocone t)
  have hL : IsColimit (L.mapCocone t) := isColimitOfPreserves L (colimit.isColimit _)
  have hK : IsColimit tK := (IsColimit.precomposeInvEquiv e _).symm hL
  let eF : ((K ⋙ R) ⋙ L) ⋙ F ≅ K ⋙ F := Functor.isoWhiskerRight e F
  let tF := (Cocone.precompose eF.inv).obj ((L ⋙ F).mapCocone t)
  have hF : IsColimit tF := (IsColimit.precomposeInvEquiv eF _).symm
    (isColimitOfPreserves (L ⋙ F) (colimit.isColimit _))
  have hCompare : tF ≅ F.mapCocone tK := by
    refine Cocone.ext (Iso.refl _) ?_
    intro j
    simp [tF,tK,eF,e,e₀]
  exact ⟨(hF.ofIsoColimit hCompare).ofIsoColimit
    ((Cocone.functoriality K F).mapIso (hK.uniqueUpToIso hc))⟩

def schemeModuleUnderlyingAbComplex {X : Scheme.{0}} (S : ShortComplex X.Modules) :
    ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  let S' : ShortComplex (SheafOfModules X.ringCatSheaf) := S
  S'.map (SheafOfModules.toSheaf X.ringCatSheaf)

theorem shortExact_schemeModuleUnderlyingAb {X : Scheme.{0}} (S : ShortComplex X.Modules)
    (hS : S.ShortExact) : (schemeModuleUnderlyingAbComplex S).ShortExact := by
  let : PreservesFiniteColimits (SheafOfModules.toSheaf.{0} X.ringCatSheaf) :=
    schemeModuleUnderlyingAb_preservesFiniteColimits X
  let S' : ShortComplex (SheafOfModules X.ringCatSheaf) := S
  have h : S'.ShortExact := hS
  exact h.map_of_exact _

end WP.AlgebraicGeometry.MarkedCurves
