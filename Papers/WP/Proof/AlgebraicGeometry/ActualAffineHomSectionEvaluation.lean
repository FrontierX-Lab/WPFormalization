import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleSections
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomSheaf

/-! Evaluating the actual local Hom sheaf on the whole original affine
open is equivalent to taking linear maps of the actual sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

private def restrictionIsoEquivalence {Y Z : Scheme.{u}} (e : Y ≅ Z) :
    Z.Modules ≌ Y.Modules := by
  let G := Scheme.Modules.restrictFunctor e.hom
  let F := Scheme.Modules.restrictFunctor e.inv
  exact CategoryTheory.Equivalence.mk G F
    (Scheme.Modules.restrictFunctorId.symm ≪≫
      (Scheme.Modules.restrictFunctorCongr e.inv_hom_id).symm ≪≫
      Scheme.Modules.restrictFunctorComp e.inv e.hom)
    ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫
      Scheme.Modules.restrictFunctorId)

variable {X : Scheme.{u}} (M N : X.Modules) {U : X.Opens}

private abbrev terminal (U : X.Opens) : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))

/-- Evaluate a local morphism at the original open itself, with its
original coefficient ring action. -/
def actualHomSectionEvaluation (φ : HomSection X M N U) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  (φ.val.app (terminal U)).hom

/-- Evaluation commutes with the original restriction for every
local linear morphism and every actual section. -/
theorem actualHomSectionEvaluation_restrict {V : X.Opens} (h : V ≤ U)
    (φ : HomSection X M N U) (m : Γ(M, U)) :
    actualHomSectionEvaluation M N (restrict X M N h φ) (openModuleRestriction M h m) =
      openModuleRestriction N h (actualHomSectionEvaluation M N φ m) := by
  let a : Over.mk (homOfLE h) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE h)
  exact PresheafOfModules.naturality_apply φ.val a.op m

private abbrev A (U : X.Opens) := Γ(X, U)

private def specHomEquiv {R : CommRingCat.{u}}
    (P Q : (Spec R).Modules) [P.IsQuasicoherent] :
    (P ⟶ Q) ≃ ((moduleSpecΓFunctor (R := R)).obj P ⟶
      (moduleSpecΓFunctor (R := R)).obj Q) :=
  (Iso.homCongr (asIso P.fromTildeΓ).symm (Iso.refl Q)).trans
    ((tilde.adjunction (R := R)).homEquiv _ _)

private theorem specHomEquiv_apply {R : CommRingCat.{u}}
    (P Q : (Spec R).Modules) [P.IsQuasicoherent] (φ : P ⟶ Q) :
    specHomEquiv P Q φ = (moduleSpecΓFunctor (R := R)).map φ := by
  change (tilde.adjunction (R := R)).homEquiv _ _ (P.fromTildeΓ ≫ φ ≫ 𝟙 _) = _
  rw [Category.comp_id, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  exact (tilde.adjunction (R := R)).right_triangle_components P ▸ Category.id_comp _

variable (hU : IsAffineOpen U)

private def overAffineEquiv :
    SheafOfModules (X.ringCatSheaf.over U) ≌ (Spec (A U)).Modules :=
  (Scheme.Modules.overEquiv U).trans (restrictionIsoEquivalence hU.isoSpec.symm)

private def overAffineRestrictionIso :
    (SheafOfModules.overFunctor X.ringCatSheaf U) ⋙ (overAffineEquiv hU).functor ≅
      Scheme.Modules.restrictFunctor hU.fromSpec :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (Scheme.Modules.overFunctorEquiv U) _ ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).symm

private abbrev G (U : X.Opens) := moduleSpecΓFunctor (R := A U)

private abbrev W := U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ ⊤)
private abbrev overImage := U.overEquivalence.inverse.obj (hU.isoSpec.inv ''ᵁ ⊤)

private theorem imageTop_eq : W hU = U := by
  change U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ (⊤ : (Spec (A U)).Opens)) = U
  rw [← Scheme.Hom.comp_image]
  exact hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec

private theorem overImage_eq : overImage hU = Over.mk (𝟙 U) := by
  refine CostructuredArrow.obj_ext _ _ (imageTop_eq hU) ?_
  apply Subsingleton.elim

private def overAffineSections (M : X.Modules) :
    (G U).obj ((overAffineEquiv hU).functor.obj (M.over U)) ≅ ModuleCat.of (A U) Γ(M, U) :=
  (G U).mapIso ((overAffineRestrictionIso hU).app M) ≪≫
    (affineOpenModuleSections M hU).toModuleIso

set_option maxHeartbeats 1100000 in
-- Compose the two actual equalities of original affine opens.
private theorem overAffineSections_apply (M : X.Modules)
    (m : (G U).obj ((overAffineEquiv hU).functor.obj (M.over U))) :
    (overAffineSections hU M).hom m =
      M.presheaf.map (eqToHom (imageTop_eq hU).symm).op (show Γ(M, W hU) from m) := by
  let J := hU.fromSpec ''ᵁ (⊤ : (Spec (A U)).Opens)
  have hJ : J = U :=
    hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have hW : J = W hU := Scheme.Hom.comp_image _ _ _
  change M.presheaf.map (eqToHom hJ.symm).op
    (M.presheaf.map (eqToHom hW).op (show Γ(M, W hU) from m)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]

private instance overAffineQC (M : X.Modules) [M.IsQuasicoherent] :
    ((overAffineEquiv hU).functor.obj (M.over U)).IsQuasicoherent := by
  have h : (M.restrict hU.fromSpec).IsQuasicoherent := inferInstance
  let i := (overAffineRestrictionIso hU).app M
  exact (SheafOfModules.isQuasicoherent ((Spec (A U)).ringCatSheaf)).prop_of_iso i.symm h

private def affineHomEquiv [M.IsQuasicoherent] :
    HomSection X M N U ≃ (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) := by
  let e := overAffineEquiv hU
  exact e.fullyFaithfulFunctor.homEquiv.trans
    ((specHomEquiv (e.functor.obj (M.over U)) (e.functor.obj (N.over U))).trans
      ((Iso.homCongr (overAffineSections hU M) (overAffineSections hU N)).trans
        ModuleCat.homEquiv))

set_option maxHeartbeats 1100000 in
-- Evaluate the actual transported morphism at the whole open.
private theorem affineHomEquiv_apply [M.IsQuasicoherent] (φ : HomSection X M N U) :
    affineHomEquiv M N hU φ = actualHomSectionEvaluation M N φ := by
  ext m
  obtain ⟨z, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (overAffineSections hU M).hom).surjective m
  change (overAffineSections hU N).hom
    (specHomEquiv _ _ ((overAffineEquiv hU).functor.map φ)
      ((overAffineSections hU M).inv ((overAffineSections hU M).hom z))) = _
  rw [specHomEquiv_apply, Iso.hom_inv_id_apply, overAffineSections_apply, overAffineSections_apply]
  let a : (Over U)ᵒᵖ := op (overImage hU)
  let e : a ⟶ terminal U := (eqToHom (overImage_eq hU).symm).op
  have h := (PresheafOfModules.naturality_apply φ.val e z).symm
  have he : (Over.forget U).map e.unop = eqToHom (imageTop_eq hU).symm :=
    Subsingleton.elim _ _
  change N.presheaf.map (((Over.forget U).map e.unop).op) (φ.val.app a z) =
    actualHomSectionEvaluation M N φ (M.presheaf.map (((Over.forget U).map e.unop).op) z) at h
  rw [he] at h
  exact h

/-- On every original affine open, the genuine Hom sections identify
linearly with maps of the actual section modules by literal evaluation. -/
def actualAffineHomSectionEquiv (hU : IsAffineOpen U) [M.IsQuasicoherent] :
    HomSection X M N U ≃ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) :=
  LinearEquiv.ofBijective
    { toFun := actualHomSectionEvaluation M N
      map_add' := by intro φ ψ; ext m; rfl
      map_smul' := by
        intro r φ
        ext m
        change ((r • φ).val.app (terminal U)) m = r • (φ.val.app (terminal U)) m
        rw [smul_app]
        change X.presheaf.map ((𝟙 U).op) r • _ = _
        rw [op_id, X.presheaf.map_id, ConcreteCategory.id_apply] }
    (by
      change Function.Bijective (actualHomSectionEvaluation (U := U) M N)
      have h : (fun φ => affineHomEquiv M N hU φ) = actualHomSectionEvaluation M N :=
        funext (affineHomEquiv_apply M N hU)
      rw [← h]
      exact (affineHomEquiv M N hU).bijective)

/-- The affine comparison computes by evaluating the literal original
local morphism on its original whole-open section. -/
theorem actualAffineHomSectionEquiv_apply [M.IsQuasicoherent] (φ : HomSection X M N U) :
    actualAffineHomSectionEquiv M N hU φ = actualHomSectionEvaluation M N φ := rfl

end WP.AlgebraicGeometry.MarkedCurves
