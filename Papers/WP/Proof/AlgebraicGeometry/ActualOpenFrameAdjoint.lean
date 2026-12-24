import Papers.WP.Proof.Geometry.ActualModuleHomPullbackComposition
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! Read the adjunct of an actual module frame under the genuine
open restriction and its further pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem homEquiv_comp_conjugate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {M : C} {N : D} (t : L₁.obj M ⟶ N) :
    b.homEquiv M N (α.app M ≫ t) =
      a.homEquiv M N t ≫ (conjugateEquiv a b α).app N := by
  simp only [Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv, Category.assoc,
    ← (conjugateEquiv a b α).naturality t, Category.assoc]

variable {X Y Z : Scheme.{0}} (i : Y ⟶ Z) [IsOpenImmersion i] (g : X ⟶ Y)
  {M : Z.Modules} {N : X.Modules}

set_option maxHeartbeats 1600000 in
-- The stock open restriction adjunct and the genuine pullback unit retain both original section maps.
/-- The true pullback of a given frame on an open subscheme has
adjunct obtained by restricting sections to the open and then using
the original unit-to-pushforward map on that frame. -/
theorem actualOpenFrame_pullback_adjoint
    (r : M.restrict i ⟶ unit Y) (z : unit X ⟶ N) :
    let P := Scheme.Modules.pullback g
    let Q := Scheme.Modules.pushforward i
    let E := Scheme.Modules.restrictFunctorIsoPullback i
    let d := (Scheme.Modules.pullbackComp g i).inv.app M ≫
      P.map (E.inv.app M ≫ r) ≫ (unitPullbackIso g).hom ≫ z
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv M N d =
      (Scheme.Modules.restrictAdjunction i).unit.app M ≫
        Q.map (r ≫ SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward g).map z) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app N := by
  intro P Q E d
  let a := Scheme.Modules.pullbackPushforwardAdjunction i
  let b := Scheme.Modules.pullbackPushforwardAdjunction g
  let c := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)
  let J := Scheme.Modules.restrictAdjunction i
  let D := Scheme.Modules.pushforward g
  let t := P.map (E.inv.app M ≫ r) ≫ (unitPullbackIso g).hom ≫ z
  have hi : a.homEquiv M ((Scheme.Modules.restrictFunctor i).obj M) (E.inv.app M) =
      J.unit.app M := by
    rw [Adjunction.homEquiv_unit]
    have h := Adjunction.unit_leftAdjointUniq_hom_app J a M
    change J.unit.app M ≫ Q.map (E.hom.app M) = a.unit.app M at h
    rw [← h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id (J.unit.app M)
  have hg : b.homEquiv (unit Y) N ((unitPullbackIso g).hom ≫ z) =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫ D.map z := by
    rw [Adjunction.homEquiv_naturality_right]
    congr 1
    exact Equiv.apply_symm_apply _ _
  change c.homEquiv M N ((Scheme.Modules.pullbackComp g i).inv.app M ≫ t) = _
  rw [homEquiv_comp_conjugate (a.comp b) c, Scheme.Modules.conjugateEquiv_pullbackComp_inv]
  change a.homEquiv M _ (b.homEquiv _ N t) ≫ _ = _
  change a.homEquiv M _ (b.homEquiv _ N (P.map (E.inv.app M ≫ r) ≫
    ((unitPullbackIso g).hom ≫ z))) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, hg, Category.assoc (E.inv.app M),
    Adjunction.homEquiv_naturality_right, hi]
  exact Category.assoc _ _ _

/-- Changing an actual morphism by equality transports its pullback
adjunct by the literal inverse pushforward comparison. -/
theorem actualPullbackAdjoint_congr {X Z : Scheme.{0}} {f g : X ⟶ Z} (h : f = g)
    {M : Z.Modules} {N : X.Modules} (a : (Scheme.Modules.pullback g).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N
      ((Scheme.Modules.pullbackCongr h).hom.app M ≫ a) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N a ≫
        (Scheme.Modules.pushforwardCongr h).inv.app N := by
  subst g
  have hp : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl
  have hq : (Scheme.Modules.pushforwardCongr (rfl : f = f)).inv.app N = 𝟙 _ := by
    ext U x
    simp only [Scheme.Modules.pushforwardCongr_inv_app_app, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [hp, hq, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1750000 in
-- Read the actual open adjunction at the specified original open and use the unit coefficient map.
/-- Reading a frame coefficient on the original open gives the
literal scalar in the pulled frame after the actual composite map. -/
theorem actualOpenFrame_pullback_adjoint_app {u : X ⟶ Z} (h : u = g ≫ i)
    (r : M.restrict i ⟶ unit Y) (z : unit X ⟶ N) (V : Z.Opens)
    (x : Γ(M, V)) (c : Γ(Z, V))
    (hr : r.app (i ⁻¹ᵁ V) (M.presheaf.map (homOfLE (i.image_preimage_le V)).op x) =
      i.app V c) :
    let d := (Scheme.Modules.pullbackCongr h).hom.app M ≫
      (Scheme.Modules.pullbackComp g i).inv.app M ≫
        (Scheme.Modules.pullback g).map
          ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app M ≫ r) ≫
        (unitPullbackIso g).hom ≫ z
    ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv M N d).app V x =
      z.app (u ⁻¹ᵁ V) (u.app V c) := by
  subst u
  change ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv M N
    ((𝟙 _) ≫ (Scheme.Modules.pullbackComp g i).inv.app M ≫
      (Scheme.Modules.pullback g).map
          ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app M ≫ r) ≫
      (unitPullbackIso g).hom ≫ z)).app V x = _
  rw [Category.id_comp, actualOpenFrame_pullback_adjoint]
  simp only [schemeHom_comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.pushforwardComp_hom_app_app]
  change (r ≫ SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward g).map z).app (i ⁻¹ᵁ V)
        (M.presheaf.map (homOfLE (i.image_preimage_le V)).op x) = _
  rw [schemeHom_comp_apply r, schemeHom_comp_apply
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom), hr,
    unitCoefficient_app, Scheme.Modules.pushforward_map_app, Scheme.Hom.comp_app]
  rfl

/-- The actual scheme inverse-image adjunction along a composite
agrees with the iterated adjunct and the stock pushforward comparison. -/
theorem actualModulePullbackAdjoint_comp
    {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {N : X.Modules}
    (a : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M N
        ((Scheme.Modules.pullbackComp f g).inv.app M ≫ a) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M
        ((Scheme.Modules.pushforward f).obj N)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ a) ≫
          (Scheme.Modules.pushforwardComp f g).hom.app N := by
  let F := Scheme.Modules.pullbackPushforwardAdjunction f
  let G := Scheme.Modules.pullbackPushforwardAdjunction g
  let H := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  change H.homEquiv M N ((Scheme.Modules.pullbackComp f g).inv.app M ≫ a) = _
  rw [homEquiv_comp_conjugate (G.comp F) H, Scheme.Modules.conjugateEquiv_pullbackComp_inv]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
