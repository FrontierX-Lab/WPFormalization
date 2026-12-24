import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChangeSections
import Papers.WP.Proof.Geometry.ModuleHomSheafPullback

/-! The comparison between associated modules and affine inverse images
respects actual composite affine maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1600
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)

private theorem specMap_comp_eq : Spec.map (f ≫ g) = Spec.map g ≫ Spec.map f := by
  rw [Spec.map_comp]

private abbrev P (f : A ⟶ B) := Scheme.Modules.pullback (Spec.map f)
private abbrev Q (f : A ⟶ B) := Scheme.Modules.pushforward (Spec.map f)
private abbrev adjP (f : A ⟶ B) := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
private abbrev adjE (f : A ⟶ B) := ModuleCat.extendRestrictScalarsAdj f.hom

/-- The exact affine pullback along a composite identifies to iterated
scheme inverse image using the original spectrum maps. -/
def affinePullbackCompositeIso : P (f ≫ g) ≅ P f ⋙ P g :=
  Scheme.Modules.pullbackCongr (specMap_comp_eq f g) ≪≫
    (Scheme.Modules.pullbackComp (Spec.map g) (Spec.map f)).symm

private def affinePushforwardCompositeIso : Q g ⋙ Q f ≅ Q (f ≫ g) :=
  Scheme.Modules.pushforwardComp (Spec.map g) (Spec.map f) ≪≫
    Scheme.Modules.pushforwardCongr (specMap_comp_eq f g).symm

private theorem pullbackCongr_hom_mate {X Y : Scheme.{u}} {a b : X ⟶ Y} (h : a = b) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction b)
      (Scheme.Modules.pullbackPushforwardAdjunction a) (Scheme.Modules.pullbackCongr h).hom =
      (Scheme.Modules.pushforwardCongr h.symm).hom := by
  subst b
  change conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction a)
    (Scheme.Modules.pullbackPushforwardAdjunction a) (𝟙 _) = _
  rw [conjugateEquiv_id]
  ext M U x
  change x = M.presheaf.map (𝟙 _) x
  simp

private theorem affinePullbackCompositeIso_mate :
    conjugateEquiv ((adjP f).comp (adjP g)) (adjP (f ≫ g))
      (affinePullbackCompositeIso f g).hom = (affinePushforwardCompositeIso f g).hom := by
  simp only [affinePullbackCompositeIso, affinePushforwardCompositeIso, Iso.trans_hom, Iso.symm_hom]
  rw [← conjugateEquiv_comp _ (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g ≫ Spec.map f)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, pullbackCongr_hom_mate]

private theorem affineExtendScalarsComp_mate :
    conjugateEquiv ((adjE f).comp (adjE g)) (adjE (f ≫ g))
      (ModuleCat.extendScalarsComp f.hom g.hom).hom =
      (ModuleCat.restrictScalarsComp f.hom g.hom).inv := by
  simp only [ModuleCat.extendScalarsComp, conjugateIsoEquiv_symm_apply_hom]
  exact Equiv.apply_symm_apply (conjugateEquiv ((adjE f).comp (adjE g)) (adjE (f ≫ g))) _

private theorem affineAssociatedModuleBaseChange_mate (f : A ⟶ B) :
    conjugateEquiv ((tilde.adjunction (R := A)).comp (adjP f))
      ((adjE f).comp (tilde.adjunction (R := B))) (affineAssociatedModuleBaseChangeIso f).inv =
      (affinePushforwardGlobalSectionsIso f).hom := by
  change conjugateEquiv _ _
    (Adjunction.leftAdjointUniq
      (((tilde.adjunction (R := A)).comp (adjP f)).ofNatIsoRight (affinePushforwardGlobalSectionsIso f))
      ((adjE f).comp (tilde.adjunction (R := B)))).inv = _
  rw [leftAdjointUniq_inv_eq_mate, Equiv.apply_symm_apply]

private theorem affinePushforwardGlobalSectionsIso_comp :
    (pasteRightSquareIso (affinePushforwardGlobalSectionsIso f) (affinePushforwardGlobalSectionsIso g)
      (ModuleCat.restrictScalarsComp f.hom g.hom).symm (affinePushforwardCompositeIso f g)).hom =
    (affinePushforwardGlobalSectionsIso (f ≫ g)).hom := by
  ext N x
  change _ = ((affinePushforwardGlobalSectionsIso (f ≫ g)).hom.app N) x
  rw [affinePushforwardGlobalSectionsIso_apply]
  simp only [pasteRightSquareIso, affinePushforwardCompositeIso, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, NatTrans.comp_app, Category.id_comp, ModuleCat.comp_apply]
  change N.presheaf.map (eqToHom (rfl : (⊤ : (Spec C).Opens) = ⊤)).op x = x
  simp

/-- The affine associated-module comparison for a composite agrees with
pasting its two exact scheme and scalar comparisons. -/
theorem affineAssociatedModuleBaseChangeIso_comp :
    pasteSquareIso (affineAssociatedModuleBaseChangeIso f) (affineAssociatedModuleBaseChangeIso g)
      (ModuleCat.extendScalarsComp f.hom g.hom) (affinePullbackCompositeIso f g) =
    affineAssociatedModuleBaseChangeIso (f ≫ g) := by
  apply Iso.ext_inv
  apply (conjugateEquiv ((tilde.adjunction (R := A)).comp (adjP (f ≫ g)))
    ((adjE (f ≫ g)).comp (tilde.adjunction (R := C)))).injective
  rw [pasteSquareIso_mate (tilde.adjunction (R := A)) (tilde.adjunction (R := B))
    (tilde.adjunction (R := C)) (adjE f) (adjE g) (adjE (f ≫ g))
    (adjP f) (adjP g) (adjP (f ≫ g))
    (affineAssociatedModuleBaseChangeIso f) (affineAssociatedModuleBaseChangeIso g)
    (ModuleCat.extendScalarsComp f.hom g.hom) (affinePullbackCompositeIso f g)
    (ModuleCat.restrictScalarsComp f.hom g.hom).symm (affinePushforwardCompositeIso f g)
    (affinePushforwardGlobalSectionsIso f) (affinePushforwardGlobalSectionsIso g)
    (affineExtendScalarsComp_mate f g) (affinePullbackCompositeIso_mate f g)
    (affineAssociatedModuleBaseChange_mate f) (affineAssociatedModuleBaseChange_mate g),
    affineAssociatedModuleBaseChange_mate]
  exact affinePushforwardGlobalSectionsIso_comp f g

end WP.AlgebraicGeometry.MarkedCurves
