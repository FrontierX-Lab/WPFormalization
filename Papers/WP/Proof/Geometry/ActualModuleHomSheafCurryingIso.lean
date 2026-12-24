import Papers.WP.Proof.Geometry.ActualModuleHomSheafCurrying
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! A pointwise bilinear curry is invertible from its exact
multiplications on actual framed opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.ModuleHomSheaf

variable (X : Scheme.{0}) (A B D M : X.Modules)
  (μ : ∀ U : X.Opens, Γ(A, U) →ₗ[Γ(X, U)] (Γ(B, U) →ₗ[Γ(X, U)] Γ(D, U)))
  (hμ : ∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(A, U)) (b : Γ(B, U)),
    D.presheaf.map (homOfLE h).op (μ U a b) =
      μ V (A.presheaf.map (homOfLE h).op a) (B.presheaf.map (homOfLE h).op b))

private abbrev frameSection (U : X.Opens)
    (e : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) : Γ(A, U) :=
  e.inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))

set_option maxRecDepth 3100 in
set_option maxHeartbeats 3650000 in
-- On each actual basis open, read the curried map through the original unit frame.
/-- Actual framewise multiplication isomorphisms on an open basis make
the natural curried map an isomorphism of the original Hom sheaves. -/
theorem actualBilinearSectionCurry_isIso_of_basis {ι : Type} (U : ι → X.Opens)
    (hBasis : Opens.IsBasis (Set.range U))
    (e : ∀ i, A.over (U i) ≅ (SheafOfModules.unit X.ringCatSheaf).over (U i))
    (hFrame : ∀ i, IsIso (actualBilinearSectionLeft X A B D μ hμ (U i) (frameSection X A (U i) (e i)))) :
    IsIso (actualBilinearSectionCurry X A B D M μ hμ) := by
  let c := actualBilinearSectionCurry X A B D M μ hμ
  have hc : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map c) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    intro i
    let V := U i
    let a := frameSection X A V (e i)
    let m := actualBilinearSectionLeft X A B D μ hμ V a
    let : IsIso m := hFrame i
    let T : HomSection X D M V ≃ HomSection X B M V :=
      Iso.homCongr (asIso m).symm (Iso.refl (M.over V))
    let E :=
      (Iso.homCongr (e i) (Iso.refl ((homSheaf X B M).over V))).trans
        (unitSectionEquiv X (homSheaf X B M) V)
    let Q := T.trans E.symm
    have hE (t : HomSection X A (homSheaf X B M) V) :
        E t = evaluation X A (homSheaf X B M) V t a := by
      change unitSectionEquiv X (homSheaf X B M) V
        ((e i).inv ≫ t ≫ 𝟙 ((homSheaf X B M).over V)) = _
      rw [Category.comp_id, unitSectionEquiv_apply] <;> rfl
    have hh (t : HomSection X D M V) : c.app V t = Q t := by
      have hT : T t = m ≫ t := by
        change m ≫ t ≫ 𝟙 (M.over V) = _
        rw [Category.comp_id]
      apply E.injective
      rw [show E (Q t) = T t from E.apply_symm_apply (T t), hT, hE] <;>
        exact actualBilinearSectionCurry_evaluation X A B D M μ hμ V t a
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (fun t : HomSection X D M V ↦ c.app V t)
    exact (funext hh).symm ▸ Q.bijective
  have hp : IsIso ((Scheme.Modules.toPresheaf X).map c) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map c))
    infer_instance
  exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf X)

end WP.Geometry.ModuleHomSheaf
