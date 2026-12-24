import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffineKernelPresentations

/-! Affine pushforward preserves quasicoherence, using restriction to the spectra
of the actual affine section rings on both sides of each chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {X Y : Scheme.{0}} {U : X.Opens}

open Scheme.Modules
variable (f : Y ⟶ X) (N : Y.Modules)

private theorem local_unit_iso {B C : Scheme.{0}} (i : B ⟶ X) (j : C ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f ⁻¹ᵁ i.opensRange ≤ j.opensRange) :
    IsIso ((restrictFunctor i).map ((pushforward f).map
      ((restrictAdjunction j).unit.app N))) := by
  rw [← isIso_iff_of_reflects_iso _ (toPresheaf B)]
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro W
  let A := f ⁻¹ᵁ (i ''ᵁ W.unop)
  have hA : A ≤ j.opensRange := by
    apply le_trans _ h
    apply f.preimage_mono
    rw [← i.image_top_eq_opensRange]
    exact i.image_mono le_top
  have he : j ''ᵁ (j ⁻¹ᵁ A) = A := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hA]
  change IsIso (N.presheaf.map (homOfLE (j.image_preimage_le A)).op)
  have ht : homOfLE (j.image_preimage_le A) = eqToHom he := Subsingleton.elim _ _
  rw [ht]
  infer_instance

set_option maxHeartbeats 1050000 in
-- Push the unit through both routes to the affine source in the same square.
def affine_chart_push (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    ((pushforward f).obj N).restrict hU.fromSpec ≅
      (pushforward (Spec.map (f.app U))).obj (N.restrict hV.fromSpec) := by
  let i := hU.fromSpec
  let j := hV.fromSpec
  let g := Spec.map (f.app U)
  have he : j ≫ f = g ≫ i := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
  have h : f ⁻¹ᵁ i.opensRange ≤ j.opensRange := by
    dsimp only [i,j]
    rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec]
  let e := pushforwardComp j f ≪≫ pushforwardCongr he ≪≫ (pushforwardComp g i).symm
  let p := (restrictFunctor i).map ((pushforward f).map ((restrictAdjunction j).unit.app N))
  let _ : IsIso p := local_unit_iso f N i j h
  exact asIso p ≪≫ (restrictFunctor i).mapIso (e.app (N.restrict j)) ≪≫
    (restrictFunctorAdjCounitIso i).app _

theorem affine_push_qc [IsAffineHom f] [N.IsQuasicoherent] :
    ((pushforward f).obj N).IsQuasicoherent := by
  let V (i : X.affineOpens) := i.val
  have hv : iSup V = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U,hU⟩,hx⟩
  refine SheafOfModules.QuasicoherentData.isQuasicoherent
    ⟨X.affineOpens, V, (Opens.coversTop_iff X V).mpr hv, fun i => ?_⟩
  let hV := i.property.preimage f
  let M := N.restrict hV.fromSpec
  let P := (pushforward (Spec.map (f.app i.val))).obj M
  have hP : P.IsQuasicoherent := by
    rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
    exact isLocalizing_pushforward_of_isLocalizing _
      ((isIso_fromTildeΓ_iff_isLocalizing _).mp
        ((isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance))
  let _ : (((pushforward f).obj N).restrict i.property.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      (affine_chart_push f N i.property hV).symm hP
  exact local_presentation i.property _

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
