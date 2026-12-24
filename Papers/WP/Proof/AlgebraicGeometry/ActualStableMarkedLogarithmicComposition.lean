import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkingIdealComposition
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! The actual logarithmic twist composes along Cartesian changes of
stable marked families when its module coefficients compose. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B C D : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily B g n) (f : C ⟶ B)

private def markingIdealBaseChangeIso :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj
      (actualStableMarkingIdealModule F) ≅
    actualStableMarkingIdealModule (cartesianStableFamily F f) :=
  letI := actualStableMarkingIdealModule_baseChangeMap_isIso F f
  asIso (actualStableMarkingIdealModule_baseChangeMap F f)

/-- Pulling back the actual logarithmic twist, with a specified comparison
of its underlying coefficient module. -/
def actualStableMarkedLogarithmicTwist_baseChangeIsoOf
    {M : F.prestable.curve.Modules} {N : (cartesianStableFamily F f).prestable.curve.Modules}
    (e : (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj M ≅ N) :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj
      (actualStableMarkedLogarithmicTwist F M) ≅
      actualStableMarkedLogarithmicTwist (cartesianStableFamily F f) N :=
  actualStableMarkedLogarithmicTwist_baseChangeIso F f M ≪≫
    homIso (cartesianStableFamily F f).prestable.curve (Iso.refl _) e

private theorem actualStableMarkedLogarithmicTwist_baseChangeIsoOf_hom
    {M : F.prestable.curve.Modules} {N : (cartesianStableFamily F f).prestable.curve.Modules}
    (e : (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj M ≅ N) :
    (actualStableMarkedLogarithmicTwist_baseChangeIsoOf F f e).hom =
      transport (pullback.fst F.prestable.projection f) (markingIdealBaseChangeIso F f) e := by
  let Y := (cartesianStableFamily F f).prestable.curve
  let a := markingIdealBaseChangeIso F f
  change (comparison (pullback.fst F.prestable.projection f) (actualStableMarkingIdealModule F) M ≫
    (homIso Y a (Iso.refl _)).hom) ≫ (homIso Y (Iso.refl _) e).hom = _
  rw [Category.assoc, homIso_comp_hom, Iso.trans_refl, Iso.refl_trans]
  rfl

private abbrev F₁ := cartesianStableFamily F f

variable (t : D ⟶ C) (v : D ⟶ B) (hv : t ≫ f = v)

private abbrev F₂ := cartesianStableFamily (F₁ F f) t
private abbrev F₀ := cartesianStableFamily F v

variable (a : MarkedFamilyIso (F₂ F f t).prestable.projection (F₀ F v).prestable.projection
  (F₂ F f t).prestable.marks (F₀ F v).prestable.marks)

private abbrev p₁ := pullback.fst F.prestable.projection f
private abbrev p₂ := pullback.fst (F₁ F f).prestable.projection t
private abbrev p₀ := pullback.fst F.prestable.projection v

variable (ha : a.iso.hom ≫ p₀ F v = p₂ F f t ≫ p₁ F f)

include hv in
private theorem markingIdealCompose :
    (inverseImagePathIso (p₁ F f) (p₂ F f t) (p₀ F v) a.iso.hom ha).app
        (actualStableMarkingIdealModule F) ≪≫
      (Scheme.Modules.pullback (p₂ F f t)).mapIso (markingIdealBaseChangeIso F f) ≪≫
        markingIdealBaseChangeIso (F₁ F f) t =
      (Scheme.Modules.pullback a.iso.hom).mapIso (markingIdealBaseChangeIso F v) ≪≫
        actualStableMarkingIdealModule_familyIso (H := F₂ F f t) (F := F₀ F v) a := by
  subst v
  have h : a = iteratedCartesianMarkedIso F.prestable.projection f t
      F.prestable.marks F.prestable.section_eq := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply pullback.hom_ext
    · exact ha.trans (iteratedPullbackIso_fst F.prestable.projection f t).symm
    · exact a.hom_over.trans (iteratedPullbackIso_snd F.prestable.projection f t).symm
  subst a
  apply Iso.ext
  exact actualStableMarkingIdealModule_baseChangeMap_comp F f t

include hv
set_option maxHeartbeats 650000 in
-- The two arguments of the exact Hom transport are the literal marking ideal and module.
/-- The actual logarithmic twists compose along the original Cartesian
marked families whenever their coefficient comparisons compose. -/
theorem actualStableMarkedLogarithmicTwist_baseChangeIso_comp
    {M : F.prestable.curve.Modules}
    {M₁ : (F₁ F f).prestable.curve.Modules} {M₂ : (F₂ F f t).prestable.curve.Modules}
    {M₀ : (F₀ F v).prestable.curve.Modules}
    (u₁ : (Scheme.Modules.pullback (p₁ F f)).obj M ≅ M₁)
    (u₂ : (Scheme.Modules.pullback (p₂ F f t)).obj M₁ ≅ M₂)
    (u₀ : (Scheme.Modules.pullback (p₀ F v)).obj M ≅ M₀)
    (u : (Scheme.Modules.pullback a.iso.hom).obj M₀ ≅ M₂)
    (hu : (inverseImagePathIso (p₁ F f) (p₂ F f t) (p₀ F v) a.iso.hom ha).app M ≪≫
      (Scheme.Modules.pullback (p₂ F f t)).mapIso u₁ ≪≫ u₂ =
      (Scheme.Modules.pullback a.iso.hom).mapIso u₀ ≪≫ u) :
    (inverseImagePathIso (p₁ F f) (p₂ F f t) (p₀ F v) a.iso.hom ha).app
      (actualStableMarkedLogarithmicTwist F M) ≪≫
        (Scheme.Modules.pullback (p₂ F f t)).mapIso
          (actualStableMarkedLogarithmicTwist_baseChangeIsoOf F f u₁) ≪≫
          actualStableMarkedLogarithmicTwist_baseChangeIsoOf (F₁ F f) t u₂ =
    (Scheme.Modules.pullback a.iso.hom).mapIso
      (actualStableMarkedLogarithmicTwist_baseChangeIsoOf F v u₀) ≪≫
      actualStableMarkedLogarithmicTwist_familyIso (H := F₂ F f t) (F := F₀ F v) a M₀ M₂ u := by
  let P := Scheme.Modules.pullback (p₂ F f t)
  let Q := Scheme.Modules.pullback a.iso.hom
  let τ := inverseImagePathIso (p₁ F f) (p₂ F f t) (p₀ F v) a.iso.hom ha
  let I := actualStableMarkingIdealModule F
  let I₁ := actualStableMarkingIdealModule (F₁ F f)
  let I₂ := actualStableMarkingIdealModule (F₂ F f t)
  let I₀ := actualStableMarkingIdealModule (F₀ F v)
  let e₁ := markingIdealBaseChangeIso F f
  let e₂ := markingIdealBaseChangeIso (F₁ F f) t
  let e₀ := markingIdealBaseChangeIso F v
  let e := actualStableMarkingIdealModule_familyIso (H := F₂ F f t) (F := F₀ F v) a
  have he : τ.app I ≪≫ P.mapIso e₁ ≪≫ e₂ = Q.mapIso e₀ ≪≫ e :=
    markingIdealCompose F f t v hv a ha
  have h : τ.hom.app (homSheaf F.prestable.curve I M) ≫
      P.map (transport (p₁ F f) e₁ u₁) ≫ transport (p₂ F f t) e₂ u₂ =
    Q.map (transport (p₀ F v) e₀ u₀) ≫ transport a.iso.hom e u :=
    transport_pasting (p₁ F f) (p₂ F f t) (p₀ F v) a.iso.hom ha
      (M := I) (N := M) (M₁ := I₁) (N₁ := M₁) (M₀ := I₀) (N₀ := M₀)
      (M₂ := I₂) (N₂ := M₂) e₁ u₁ e₂ u₂ e₀ u₀ e u he hu
  have hh : (actualStableMarkedLogarithmicTwist_familyIso
      (H := F₂ F f t) (F := F₀ F v) a M₀ M₂ u).hom = transport a.iso.hom e u := rfl
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom,
    actualStableMarkedLogarithmicTwist_baseChangeIsoOf_hom, hh]
  exact h

end WP.AlgebraicGeometry.MarkedCurves
