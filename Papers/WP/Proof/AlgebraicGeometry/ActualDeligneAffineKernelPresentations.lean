import Papers.WP.Proof.AlgebraicGeometry.AffineSchemeModuleKernel

/-! Kernels of actual quasicoherent module morphisms remain quasicoherent
by checking their presentations on the original affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {X Y : Scheme.{0}} {U : X.Opens}

theorem restriction_limits (j : Y ⟶ X) [IsOpenImmersion j] :
    PreservesLimitsOfShape WalkingParallelPair (Scheme.Modules.restrictFunctor j) := by
  let H := (whiskeringLeft _ _ Ab.{0}).obj j.opensFunctor.op
  let _ : PreservesLimitsOfShape WalkingParallelPair H :=
    whiskeringLeft_preservesLimitsOfShape WalkingParallelPair j.opensFunctor.op
  let : PreservesLimitsOfShape WalkingParallelPair
      (Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.toPresheaf Y) :=
    comp_preservesLimitsOfShape (Scheme.Modules.toPresheaf X) H
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf Y)

private def restrictionIsoEquivalence {Y Z : Scheme.{0}} (e : Y ≅ Z) :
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

variable (hU : IsAffineOpen U)

private def overAffineEquiv :
    SheafOfModules (X.ringCatSheaf.over U) ≌ (Spec Γ(X, U)).Modules :=
  (Scheme.Modules.overEquiv U).trans (restrictionIsoEquivalence hU.isoSpec.symm)

private def overAffineRestrictionIso :
    (SheafOfModules.overFunctor X.ringCatSheaf U) ⋙ (overAffineEquiv hU).functor ≅
      Scheme.Modules.restrictFunctor hU.fromSpec :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (Scheme.Modules.overFunctorEquiv U) _ ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).symm

private def present {R : CommRingCat.{0}} (N : (Spec R).Modules) [N.IsQuasicoherent] :
    N.Presentation := by
  let _ := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp (inferInstance : N.IsQuasicoherent)
  refine SheafOfModules.Presentation.ofIsIso N.fromTildeΓ ?_
  exact presentationTilde _ .univ (by simp) _ (Submodule.span_eq _)

set_option maxHeartbeats 1250000 in
-- Transport the two free modules in the presentation through the original open.
def local_presentation (N : X.Modules) [(N.restrict hU.fromSpec).IsQuasicoherent] :
    (N.over U).Presentation := by
  let E := overAffineEquiv hU
  let e := overAffineRestrictionIso hU
  let α : E.functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U)) ≅
      SheafOfModules.unit (Spec Γ(X, U)).ringCatSheaf :=
    e.app (SheafOfModules.unit X.ringCatSheaf) ≪≫ Scheme.Modules.restrictUnitIso _
  let β := E.unitIso.app _ ≪≫ E.inverse.mapIso α
  let γ := E.inverse.mapIso (e.app N).symm ≪≫ (E.unitIso.app (N.over U)).symm
  exact SheafOfModules.Presentation.ofIsIso γ.hom
    ((present (N.restrict hU.fromSpec)).map E.inverse β)

theorem kernel_qc {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (d : M ⟶ N) :
    (kernel d).IsQuasicoherent := by
  let V (i : X.affineOpens) := i.val
  have hv : iSup V = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U,hU⟩,hx⟩
  refine SheafOfModules.QuasicoherentData.isQuasicoherent
    ⟨X.affineOpens, V, (Opens.coversTop_iff X V).mpr hv, fun i => ?_⟩
  let j := i.property.fromSpec
  let F := Scheme.Modules.restrictFunctor j
  let _ := restriction_limits j
  have : (kernel (F.map d)).IsQuasicoherent := by
    rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
    exact affineModuleKernel_isLocalizing _ ((isIso_fromTildeΓ_iff_isLocalizing _).mp
      (inferInstanceAs (IsIso (M.restrict j).fromTildeΓ)))
      ((isIso_fromTildeΓ_iff_isLocalizing _).mp
        (inferInstanceAs (IsIso (N.restrict j).fromTildeΓ)))
  let _ : ((kernel d).restrict j).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso (PreservesKernel.iso F d).symm this
  exact local_presentation i.property (kernel d)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
