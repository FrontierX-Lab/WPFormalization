import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleSections
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Restrictions of quasi-coherent modules to actual principal affine
subopens are their literal localizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (M : X.Modules)

private abbrev A := Γ(X, U)
private abbrev j := hU.fromSpec

variable (W : X.Opens) (hW : W ≤ U)

private abbrev D := (j hU) ⁻¹ᵁ W

include hW in
private theorem image_preimage : (j hU) ''ᵁ D hU W = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right.mpr hW]

private theorem image_top : (j hU) ''ᵁ ⊤ = U :=
  (j hU).image_top_eq_opensRange.trans hU.opensRange_fromSpec

private theorem image_coefficients :
    X.presheaf.map (homOfLE hW).op ≫
      X.presheaf.map (eqToHom (image_preimage hU W hW)).op ≫
        ((j hU).appIso (D hU W)).hom =
      (Scheme.ΓSpecIso (A (U := U))).inv ≫
        (Spec (A (U := U))).presheaf.map (homOfLE le_top).op := by
  have hImg : X.presheaf.map (eqToHom (image_preimage hU W hW)).op ≫
      ((j hU).appIso (D hU W)).hom = (j hU).appLE W (D hU W) le_rfl := by
    rw [Scheme.Hom.appIso_hom']
    exact (j hU).map_appLE' (le_refl (D hU W)) (image_preimage hU W hW)
  rw [hImg, Scheme.Hom.map_appLE]
  change (j hU).appLE U (D hU W) _ = _
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

private def affineModulePreimageAddIso :
    Γ(M.restrict (j hU), D hU W) ≅ Γ(M, W) :=
  M.restrictAppIso (j hU) (D hU W) ≪≫
    M.presheaf.mapIso (eqToIso (image_preimage hU W hW).symm).op

private def affineModulePreimageLinearIso :
    letI := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
    Γ(M.restrict (j hU), D hU W) ≃ₗ[A (U := U)] Γ(M, W) := by
  let : Module (A (U := U)) Γ(M, W) := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
  let e := affineModulePreimageAddIso hU M W hW
  refine { e.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro r m
  change e.hom (r • m) = openCoefficientRestriction hW r • e.hom m
  rw [Scheme.Modules.smul_Spec_def]
  change (M.presheaf.map (eqToHom (image_preimage hU W hW).symm).op)
      ((M.restrictAppIso (j hU) (D hU W)).hom
        (((Spec (A (U := U))).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (A (U := U))).inv r)) • m)) = _
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply,
    M.map_smul (eqToHom (image_preimage hU W hW).symm)]
  have hc := ConcreteCategory.congr_hom (image_coefficients hU W hW) r
  have hc' :
      X.presheaf.map (eqToHom (image_preimage hU W hW)).op
          (openCoefficientRestriction hW r) =
        ((j hU).appIso (D hU W)).inv
          ((Spec (A (U := U))).presheaf.map (homOfLE le_top).op
            ((Scheme.ΓSpecIso (A (U := U))).inv r)) := by
    apply (ConcreteCategory.bijective_of_isIso ((j hU).appIso (D hU W)).hom).injective
    simpa only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] using hc
  rw [← hc', ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans,
    eqToHom_refl, op_id, X.presheaf.map_id (op W)]
  rfl

/-- Actual restriction of source sections, linear via the original
restriction of the coefficient ring to the smaller open. -/
def actualAffineModuleRestriction :
    letI := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
    Γ(M, U) →ₗ[A (U := U)] Γ(M, W) := by
  let : Module (A (U := U)) Γ(M, W) := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
  exact
    { toFun := openModuleRestriction M hW
      map_add' := map_add _
      map_smul' := fun r x => (openModuleRestriction M hW).map_smulₛₗ r x }

private theorem actualAffineModuleRestriction_natural :
    letI := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
    let N := M.restrict (j hU)
    let w : Γ(N, ⊤) →ₗ[A (U := U)] Γ(N, D hU W) :=
      ((modulesSpecToSheaf.obj N).obj.map (D hU W).leTop.op).hom
    (actualAffineModuleRestriction M W hW).comp (affineOpenModuleSections M hU).toLinearMap =
      (affineModulePreimageLinearIso hU M W hW).toLinearMap.comp w := by
  let : Module (A (U := U)) Γ(M, W) := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
  apply LinearMap.ext
  intro s
  change M.presheaf.map (homOfLE hW).op
      (M.presheaf.map (eqToHom (image_top hU).symm).op
        ((M.restrictAppIso (j hU) ⊤).hom s)) =
    M.presheaf.map (eqToHom (image_preimage hU W hW).symm).op
      ((M.restrictAppIso (j hU) (D hU W)).hom
        ((M.restrict (j hU)).presheaf.map (D hU W).leTop.op s))
  rw [Scheme.Modules.map_restrictAppIso_hom_apply]
  let t : Γ(M, (j hU) ''ᵁ ⊤) := (M.restrictAppIso (j hU) ⊤).hom s
  let f₀ : op ((j hU) ''ᵁ (⊤ : (Spec (A (U := U))).Opens)) ⟶ op U :=
    (eqToHom (image_top hU).symm).op
  let f₁ : op U ⟶ op W := (homOfLE hW).op
  let g₀ : op ((j hU) ''ᵁ (⊤ : (Spec (A (U := U))).Opens)) ⟶
      op ((j hU) ''ᵁ D hU W) := (homOfLE ((j hU).image_mono le_top)).op
  let g₁ : op ((j hU) ''ᵁ D hU W) ⟶ op W := (eqToHom (image_preimage hU W hW).symm).op
  change M.presheaf.map f₁ (M.presheaf.map f₀ t) = M.presheaf.map g₁ (M.presheaf.map g₀ t)
  have heq : f₀ ≫ f₁ = g₀ ≫ g₁ := Subsingleton.elim _ _
  simpa only [Functor.map_comp, AddCommGrpCat.comp_apply] using
    congrArg (fun k => M.presheaf.map k t) heq

set_option maxHeartbeats 1400000 in
-- Match the actual scalar actions and restriction before transporting localization.
include hU in
/-- The actual restriction of a quasi-coherent module on an affine open to
the basic open of an actual coefficient is localization away from that coefficient. -/
theorem actualAffineOpenModule_basicOpenLocalization [M.IsQuasicoherent] (a : Γ(X, U)) :
    let W := X.basicOpen a
    let hW : W ≤ U := X.basicOpen_le a
    letI := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
    IsLocalizedModule.Away a (actualAffineModuleRestriction M W hW) := by
  let W := X.basicOpen a
  let hW : W ≤ U := X.basicOpen_le a
  let N := M.restrict (j hU)
  let hD : D hU W = PrimeSpectrum.basicOpen a := hU.fromSpec_preimage_basicOpen a
  let : N.IsQuasicoherent := inferInstance
  have hLocalizing : IsLocalizing (modulesSpecToSheaf.obj N) :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance
  let w : Γ(N, ⊤) →ₗ[A (U := U)] Γ(N, D hU W) :=
    ((modulesSpecToSheaf.obj N).obj.map (D hU W).leTop.op).hom
  let : IsLocalizedModule.Away a w := by
    unfold w
    rw [hD]
    exact hLocalizing a
  let : Module (A (U := U)) Γ(M, W) := Module.compHom Γ(M, W) (openCoefficientRestriction hW)
  let e := affineModulePreimageLinearIso hU M W hW
  let e₀ := affineOpenModuleSections M hU
  have hn := actualAffineModuleRestriction_natural hU M W hW
  have h := IsLocalizedModule.of_linearEquiv (.powers a) w e
  change IsLocalizedModule (Submonoid.powers a) (actualAffineModuleRestriction M W hW)
  apply (IsLocalizedModule.comp_iff_of_bijective_right _ e₀.toLinearMap e₀.bijective).mp
  exact hn.symm ▸ h

end WP.AlgebraicGeometry.MarkedCurves
