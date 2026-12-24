import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! Pointwise evaluation of sections in inherited frames of the actual pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {ι : Type}
    (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤)

private abbrev jump (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j

private abbrev β :=
  b.inv ≫ (Scheme.Modules.pullback f).map (actualRankOneCoordinatesIso O F hO).hom ≫
    actualZariskiGluedLine_pullbackHom O (jump O F) f

private theorem adjoint_coeff :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom ≫
      (Scheme.Modules.pushforward f).map (β O F f b hO) =
    (actualRankOneCoordinatesIso O F hO).hom ≫
      actualZariskiGluedLine_pullbackAdjoint O (jump O F) f := by
  rw [← Adjunction.homEquiv_naturality_right, β, Iso.hom_inv_id_assoc,
    Adjunction.homEquiv_naturality_left, actualZariskiGluedLine_pullbackHom,
    Equiv.apply_symm_apply]

private abbrev resF {Z : Scheme.{0}} {V U : Z.Opens} (h : V ≤ U) :=
  (Z.presheaf.map (homOfLE h).op).hom

theorem actualRankOneFrame_pullback_sections {i : ι} {U : X.Opens}
    (hi : U ≤ O i) (s : Γ(M, U)) :
    actualOpenFrameSections (actualRankOneFrame_pullback O F f b hO i) (f.preimage_mono hi)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom).val.app (op U) s) =
        f.app U (actualOpenFrameSections (F i) hi s) := by
  let g := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom ≫
    (Scheme.Modules.pushforward f).map (β O F f b hO)
  let h : U ≤ U ⊓ O i := le_inf le_rfl hi
  change resF (f.preimage_mono h) ((g.val.app (op U) s).val i) = _
  unfold g
  rw [adjoint_coeff]
  let k : U ⊓ O i ≤ U := inf_le_left
  let r : Γ(X, U ⊓ O i) :=
    actualOpenFrameSections (F i) inf_le_right (M.val.map (homOfLE k).op s)
  change resF (f.preimage_mono h) (f.app (U ⊓ O i) r) = _
  refine (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) r).symm.trans ?_
  apply congrArg (f.app U)
  refine (actualOpenFrameSections_restrict (F i) inf_le_right h
    (M.val.map (homOfLE k).op s)).symm.trans ?_
  apply congrArg (actualOpenFrameSections (F i) hi)
  exact (M.val.map_comp_apply (homOfLE k).op (homOfLE h).op s).symm.trans
    (ConcreteCategory.congr_hom (M.val.presheaf.map_id (op U)) s)

end WP.AlgebraicGeometry
