import Papers.WP.Proof.AlgebraicGeometry.ActualConductorSectionPushout
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Algebra.Category.Ring.Limits

/-! Exact conductor section pullbacks on the actual affine opens
suffice for the structure sheaf pullback on the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {W N D X : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D) (f : N ⟶ X) (g : D ⟶ X)
  (h : a ≫ f = b ≫ g)

private abbrev overSheaf {Y : Scheme.{0}} (p : Y ⟶ X) : TopCat.Sheaf CommRingCat.{0} X.carrier :=
  (TopCat.Sheaf.pushforward CommRingCat.{0} p.base).obj Y.sheaf

private abbrev overHom {Y : Scheme.{0}} (p : Y ⟶ X) : X.sheaf ⟶ overSheaf p := ⟨p.toPshHom.c⟩

private def branchHom : overSheaf f ⟶ overSheaf (a ≫ f) :=
  ⟨(TopCat.Presheaf.pushforward CommRingCat.{0} f.base).map a.toPshHom.c⟩

private def originHom : overSheaf g ⟶ overSheaf (a ≫ f) := ⟨{
  app U := b.appLE (g ⁻¹ᵁ U.unop) ((a ≫ f) ⁻¹ᵁ U.unop) (by rw [h]; exact le_rfl)
  naturality U V v := by
    change D.presheaf.map _ ≫ b.appLE (g ⁻¹ᵁ V.unop) ((a ≫ f) ⁻¹ᵁ V.unop) _ =
      b.appLE (g ⁻¹ᵁ U.unop) ((a ≫ f) ⁻¹ᵁ U.unop) _ ≫ W.presheaf.map _
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }⟩

private theorem appLE_of_hom_eq {Y Z : Scheme.{0}} {k l : Y ⟶ Z} (hl : k = l)
    (U : Z.Opens) (V : Y.Opens) (hk : V ≤ k ⁻¹ᵁ U) (hl' : V ≤ l ⁻¹ᵁ U) :
    k.appLE U V hk = l.appLE U V hl' := by
  subst l
  rfl

include h in
private theorem conductorSheaf_w :
    overHom f ≫ branchHom a f = overHom g ≫ originHom a b f g h := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change f.app U.unop ≫ a.app (f ⁻¹ᵁ U.unop) =
    g.app U.unop ≫ b.appLE (g ⁻¹ᵁ U.unop) ((a ≫ f) ⁻¹ᵁ U.unop) _
  rw [← Scheme.Hom.comp_app, ← Scheme.Hom.comp_appLE, Scheme.Hom.app_eq_appLE]
  exact appLE_of_hom_eq h _ _ _ _

private abbrev conductorSheafComparison :
    X.sheaf ⟶ pullback (branchHom a f) (originHom a b f g h) :=
  pullback.lift (overHom f) (overHom g) (conductorSheaf_w a b f g h)

private abbrev evalSheaf (U : X.Opens) : TopCat.Sheaf CommRingCat.{0} X.carrier ⥤ CommRingCat.{0} :=
  TopCat.Sheaf.forget CommRingCat.{0} X.carrier ⋙ (evaluation _ _).obj (op U)

private instance evalSheaf_preservesPullbacks (U : X.Opens) :
    PreservesLimitsOfShape WalkingCospan (evalSheaf U) := by
  let F := TopCat.Sheaf.forget CommRingCat.{0} X.carrier
  let G := (evaluation (Opens X)ᵒᵖ CommRingCat.{0}).obj (op U)
  let _ : PreservesLimitsOfShape WalkingCospan F :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape F
  let _ : PreservesLimitsOfShape WalkingCospan G := evaluation_preservesLimitsOfShape (op U)
  exact comp_preservesLimitsOfShape (J := WalkingCospan) (F := F) (G := G)

private abbrev conductorSectionPullback (U : X.Opens) :=
  IsPullback (f.app U) (g.app U) (a.app (f ⁻¹ᵁ U))
    (b.appLE (g ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) (by rw [h]; exact le_rfl))

private theorem comparison_fac_fst (U : X.Opens) :
    (evalSheaf U).map (conductorSheafComparison a b f g h) ≫
      (evalSheaf U).map (pullback.fst (branchHom a f) (originHom a b f g h)) = f.app U := by
  rw [← Functor.map_comp, pullback.lift_fst]
  rfl

private theorem comparison_fac_snd (U : X.Opens) :
    (evalSheaf U).map (conductorSheafComparison a b f g h) ≫
      (evalSheaf U).map (pullback.snd (branchHom a f) (originHom a b f g h)) = g.app U := by
  rw [← Functor.map_comp, pullback.lift_snd]
  rfl

private theorem comparison_isIso_of_pullback (U : X.Opens)
    (H : conductorSectionPullback a b f g h U) :
    IsIso ((evalSheaf U).map (conductorSheafComparison a b f g h)) := by
  let E := evalSheaf U
  let _ : PreservesLimitsOfShape WalkingCospan E := evalSheaf_preservesPullbacks U
  let I := (IsPullback.of_hasPullback (branchHom a f) (originHom a b f g h)).map E
  let H' : IsPullback (f.app U) (g.app U)
      (E.map (branchHom a f)) (E.map (originHom a b f g h)) := H
  let e := H'.isoIsPullback _ _ I
  have he : E.map (conductorSheafComparison a b f g h) = e.hom := by
    apply I.hom_ext
    · exact (comparison_fac_fst a b f g h U).trans (H'.isoIsPullback_hom_fst _ _ I).symm
    · exact (comparison_fac_snd a b f g h U).trans (H'.isoIsPullback_hom_snd _ _ I).symm
  rw [he]
  infer_instance

set_option maxHeartbeats 1200000 in
-- The globally evaluated sheaf pullback retains the exact original restrictions.
/-- A conductor section pullback on the original affine opens yields
exact section pullbacks on every original open. -/
theorem actualConductorSectionPullback_of_affine
    (H : ∀ U : X.Opens, IsAffineOpen U → conductorSectionPullback a b f g h U) :
    ActualConductorSectionPullback a b f g h := by
  have hRange : Set.range (fun U : X.affineOpens ↦ U.val) = X.affineOpens := by
    ext U
    exact ⟨fun ⟨V, hV⟩ ↦ hV ▸ V.property, fun hU ↦ ⟨⟨U, hU⟩, rfl⟩⟩
  have hBasis : Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ U.val)) :=
    hRange.symm ▸ X.isBasis_affineOpens
  let m := conductorSheafComparison a b f g h
  let _ : IsIso m := TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    (fun U ↦ comparison_isIso_of_pullback a b f g h U.val (H U.val U.property))
  intro U
  let E := evalSheaf U
  let _ : PreservesLimitsOfShape WalkingCospan E := evalSheaf_preservesPullbacks U
  let I := (IsPullback.of_hasPullback (branchHom a f) (originHom a b f g h)).map E
  have H' : conductorSectionPullback a b f g h U := by
    refine I.of_iso' (asIso (E.map m)) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (comparison_fac_fst a b f g h U).trans (Category.comp_id _).symm
    · exact (comparison_fac_snd a b f g h U).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have ha : a.appLE (f ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) le_rfl = a.app (f ⁻¹ᵁ U) :=
    a.appLE_eq_app
  simpa only [ha] using H'

end WP.AlgebraicGeometry.MarkedCurves
