import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropUnchanged

/-! The reduced coincidence locus represents agreement on all reduced test schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace Scheme.IdealSheafData

variable {X Y S : Scheme.{0}}

theorem reduction_lift (X : Scheme.{0}) :
    ∃ (R : Scheme.{0}) (r : R ⟶ X), IsReduced R ∧ IsClosedImmersion r ∧
      ∀ {Y : Scheme.{0}} [IsReduced Y] (y : Y ⟶ X), ∃ w : Y ⟶ R, w ≫ r = y := by
  let J := vanishingIdeal (⊤ : Closeds X)
  let r := J.subschemeι
  have hr : Surjective r := by
    constructor
    apply Set.range_eq_univ.mp
    rw [show r = J.subschemeι from rfl, range_subschemeι]
    unfold J
    rw [coe_support_vanishingIdeal]
    rfl
  refine ⟨J.subscheme,r,vanishingIdeal_subscheme_isReduced _,inferInstance,?_⟩
  intro Y hY y
  let l := pullback.fst y r
  let _ : Surjective l := MorphismProperty.of_isPullback (IsPullback.of_hasPullback y r).flip hr
  let _ := isIso_of_isClosedImmersion_of_surjective l
  refine ⟨inv l ≫ pullback.snd y r,?_⟩
  rw [Category.assoc, ← pullback.condition]
  exact IsIso.inv_hom_id_assoc l _

theorem reduced_coincidence (p : X ⟶ S) [IsSeparated p] (a b : S ⟶ X)
    (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _) :
    ∃ (T : Scheme.{0}) (j : T ⟶ S), IsClosedImmersion j ∧ IsReduced T ∧
      j ≫ a = j ≫ b ∧ ∀ {Y : Scheme.{0}} [IsReduced Y] (x : Y ⟶ S),
        x ≫ a = x ≫ b → ∃ y : Y ⟶ T, y ≫ j = x := by
  let _ : IsClosedImmersion b := by
    have _ : IsClosedImmersion (b ≫ p) := by rw [hb]; infer_instance
    exact IsClosedImmersion.of_comp b p
  have he : pullback.fst a b ≫ a = pullback.snd a b ≫ b := pullback.condition
  have hf : pullback.fst a b = pullback.snd a b := by
    simpa only [Category.assoc, ha, hb, Category.comp_id] using congrArg (· ≫ p) he
  obtain ⟨T,r,hT,hr,hl⟩ := reduction_lift (pullback a b)
  refine ⟨T,r ≫ pullback.fst a b,inferInstance,hT,?_,?_⟩
  · rw [Category.assoc, Category.assoc, he, hf]
  intro Y hY x hx
  obtain ⟨y,hy⟩ := hl (pullback.lift x x hx)
  exact ⟨y,by rw [← Category.assoc, hy, pullback.lift_fst]⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
