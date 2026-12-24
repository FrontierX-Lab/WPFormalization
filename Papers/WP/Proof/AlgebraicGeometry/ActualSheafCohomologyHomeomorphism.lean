import Papers.WP.Proof.AlgebraicGeometry.NativeStructureSheafOpenRestriction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-! Native additive sheaf cohomology is transported by the literal pushforward
under an isomorphism of the original topological spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

private abbrev A := AddCommGrpCat.{0}

private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

private abbrev U (X : TopCat.{0}) := fullyFaithfulSheafToPresheaf (J X) A

/-- Transporting additive sheaves by an actual homeomorphism uses its genuine
pushforward on every open. -/
def additiveSheafPushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) :
    AdditiveSheaves X ≌ AdditiveSheaves Y where
  functor := TopCat.Sheaf.pushforward A e.hom
  inverse := TopCat.Sheaf.pushforward A e.inv
  unitIso := NatIso.ofComponents (fun F =>
    (U X).preimageIso ((TopCat.Presheaf.presheafEquivOfIso A e).unitIso.app F.obj))
    (fun f => (sheafToPresheaf (J X) A).map_injective
      ((TopCat.Presheaf.presheafEquivOfIso A e).unitIso.hom.naturality f.hom))
  counitIso := NatIso.ofComponents (fun F =>
    (U Y).preimageIso ((TopCat.Presheaf.presheafEquivOfIso A e).counitIso.app F.obj))
    (fun f => (sheafToPresheaf (J Y) A).map_injective
      ((TopCat.Presheaf.presheafEquivOfIso A e).counitIso.hom.naturality f.hom))
  functor_unitIso_comp F := (sheafToPresheaf (J Y) A).map_injective
    ((TopCat.Presheaf.presheafEquivOfIso A e).functor_unitIso_comp F.obj)

private def constantSheafPushforwardIso {X Y : TopCat.{0}} (e : X ≅ Y) :
    constantSheaf (J X) A ⋙ (additiveSheafPushforwardEquivalence e).functor ≅
      constantSheaf (J Y) A := by
  let E := additiveSheafPushforwardEquivalence e
  let Γ (Z : TopCat.{0}) := (sheafSections (J Z) A).obj (op (⊤ : Opens Z))
  let a := constantSheafAdj (J X) A (isTerminalTop (α := Opens X))
  let b := constantSheafAdj (J Y) A (isTerminalTop (α := Opens Y))
  have i : E.inverse ⋙ Γ X ≅ Γ Y := Iso.refl _
  exact ((a.comp E.toAdjunction).ofNatIsoRight i).leftAdjointUniq b

/-- At every degree, native additive sheaf cohomology agrees under the original
transport on all opens. -/
def nativeSheafCohomology_pushforward_equiv {X Y : TopCat.{0}} (e : X ≅ Y)
    [HasExt.{0} (AdditiveSheaves X)] [HasExt.{0} (AdditiveSheaves Y)]
    (F : AdditiveSheaves X) (n : ℕ) :
    F.H n ≃+ ((TopCat.Sheaf.pushforward A e.hom).obj F).H n := by
  let E := additiveSheafPushforwardEquivalence e
  let C := (constantSheaf (J X) A).obj (AddCommGrpCat.of (ULift ℤ))
  let T := (constantSheaf (J Y) A).obj (AddCommGrpCat.of (ULift ℤ))
  letI : E.functor.Additive := ⟨by intros; rfl⟩
  let f := AddEquiv.ofBijective (E.functor.mapExtAddHom C F n)
    (E.functor.mapExt_bijective_of_preservesInjectiveObjects C F n)
  let i : E.functor.obj C ≅ T := (constantSheafPushforwardIso e).app _
  let j := ((extFunctor n).mapIso i.symm.op).app (E.functor.obj F)
  exact f.trans j.addCommGroupIsoToAddEquiv

end WP.AlgebraicGeometry.AffineH1
