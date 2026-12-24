import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! The stock affine global-section functor reads the genuine sections on an affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)

private abbrev A := Γ(X, U)
private abbrev i := hU.fromSpec
private theorem affineOpenImageTop : i hU ''ᵁ ⊤ = U :=
  (i hU).image_top_eq_opensRange.trans hU.opensRange_fromSpec

private theorem affineOpenCoeffAppIso :
    X.presheaf.map (eqToHom (affineOpenImageTop hU)).op ≫ ((i hU).appIso ⊤).hom =
      (Scheme.ΓSpecIso (A (X := X) (U := U))).inv := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  change (hU.isoSpec.inv ≫ U.ι).appLE U ⊤ _ = _
  let j := hU.isoSpec.inv
  have hTop : (j ≫ U.ι).appLE U ⊤
      (show ⊤ ≤ (j ≫ U.ι) ⁻¹ᵁ U from by simp) =
      U.topIso.inv ≫ j.appTop := by
    have hLE : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr
    have hc := Scheme.Hom.appLE_comp_appLE j U.ι U ⊤ ⊤ (by simp) (by simp)
    rw [hLE] at hc
    exact hc.symm
  rw [hTop, hU.isoSpec_inv_appTop, Iso.inv_hom_id_assoc]

private def affineOpenModuleAddIso :
    Γ(M.restrict (i hU), ⊤) ≅ Γ(M, U) :=
  M.restrictAppIso (i hU) ⊤ ≪≫ M.presheaf.mapIso (eqToIso (affineOpenImageTop hU).symm).op

/-- For a literal affine open the scalar action on the actual restricted global
sections agrees with the original module action on the same sections. -/
def affineOpenModuleSections :
    (moduleSpecΓFunctor (R := A (X := X) (U := U))).obj (M.restrict (i hU)) ≃ₗ[A (X := X) (U := U)] Γ(M, U) := by
  let e := affineOpenModuleAddIso M hU
  refine { e.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro r m
  let m' : Γ(M.restrict (i hU), ⊤) := m
  change e.hom (r • m') = r • e.hom m'
  rw [Scheme.Modules.smul_Spec_def]
  change (M.presheaf.map (eqToHom (affineOpenImageTop hU).symm).op)
      ((M.restrictAppIso (i hU) ⊤).hom
        (((Scheme.ΓSpecIso (A (X := X) (U := U))).inv r) • m')) = _
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply,
    M.map_smul (eqToHom (affineOpenImageTop hU).symm)]
  have h := affineOpenCoeffAppIso hU
  have h' :
      X.presheaf.map (eqToHom (affineOpenImageTop hU)).op r =
        ((i hU).appIso ⊤).inv ((Scheme.ΓSpecIso (A (X := X) (U := U))).inv r) := by
    rw [← CommRingCat.comp_apply, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h']
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
    op_id, X.presheaf.map_id (op U)]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
