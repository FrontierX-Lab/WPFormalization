import Papers.WP.Proof.AlgebraicGeometry.ActualStableForgetPointYoneda

/-! The relative Yoneda representative of the one-point stabilization is a proper
flat curve, with the original nodal geometric fibres of genus g. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

open WP.Geometry.Prestable

variable (Y : M g 0)

private abbrev C := (forgetPointTests Y).FullSubcategory
private abbrev p := Y.family.prestable.projection

/-- The original relative moduli presheaf of marked lifts is represented by a
proper flat family of curves with the specified cohomological and nodal invariants. -/
theorem forgetPointLift_representable_proper_flat :
    ∃ W : (forgetPointTests Y).FullSubcategory,
      Nonempty ((forgetPointLiftPresheaf h Y).RepresentableBy W) ∧
      IsProper W.obj.hom ∧ Flat W.obj.hom ∧ LocallyOfFinitePresentation W.obj.hom ∧
      GeometricallyConnected W.obj.hom ∧ GeometricallyReduced W.obj.hom ∧
      (∀ y : Y.base, topologicalKrullDim ↥(W.obj.hom.fiber y) = 1) ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ Y.base),
        PrestableFieldFibre (pullback.snd W.obj.hom y) g :=
  ⟨forgetPointCurve Y, ⟨forgetPointLiftRepresentableBy h Y⟩, Y.family.prestable.proper,
    Y.family.prestable.flat, Y.family.prestable.lfp, Y.family.prestable.connected,
    Y.family.prestable.reduced, fun y => (Y.family.prestable.geometricFibres _
      (Y.base.fromSpecResidueField y)).dimension, Y.family.prestable.geometricFibres⟩

variable {W : C Y} (E : (forgetPointLiftPresheaf h Y).RepresentableBy W)

include E in
/-- Any Yoneda representative is isomorphic, over the given base, to the original curve. -/
theorem forgetPointLift_representative_iso :
    ∃ e : W.obj.left ≅ Y.family.prestable.curve, e.hom ≫ p Y = W.obj.hom := by
  let e := E.uniqueUpToIso (forgetPointLiftRepresentableBy h Y)
  let A := (forgetPointTests Y).ι ⋙ Over.forget Y.base
  exact ⟨A.mapIso e,Over.w e.hom.hom⟩

include E in
/-- The properties hold for any choice of representing scheme and any base change. -/
theorem forgetPointLift_representative_pullback {B : Scheme.{0}} (u : B ⟶ Y.base) :
    IsProper (pullback.snd W.obj.hom u) ∧ Flat (pullback.snd W.obj.hom u) ∧
      LocallyOfFinitePresentation (pullback.snd W.obj.hom u) ∧
      GeometricallyConnected (pullback.snd W.obj.hom u) ∧
      GeometricallyReduced (pullback.snd W.obj.hom u) ∧
      (∀ y : B, topologicalKrullDim ↥((pullback.snd W.obj.hom u).fiber y) = 1) ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ B),
        PrestableFieldFibre (pullback.snd (pullback.snd W.obj.hom u) y) g := by
  obtain ⟨e,he⟩ := forgetPointLift_representative_iso h Y E
  have H : IsPullback e.hom W.obj.hom (p Y) (𝟙 Y.base) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  have G := (IsPullback.of_hasPullback W.obj.hom u).paste_horiz H
  rw [Category.comp_id] at G
  have hf (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ B) :
      PrestableFieldFibre (pullback.snd (pullback.snd W.obj.hom u) y) g := by
    have A := (IsPullback.of_hasPullback (pullback.snd W.obj.hom u) y).paste_horiz G
    exact prestableFieldFibre_of_iso (Y.family.prestable.geometricFibres K (y ≫ u))
      A.isoPullback A.isoPullback_hom_snd
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) G Y.family.prestable.proper,
    MorphismProperty.of_isPullback (P := @Flat) G Y.family.prestable.flat,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) G Y.family.prestable.lfp,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) G Y.family.prestable.connected,
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) G Y.family.prestable.reduced,
    fun y => (hf _ (B.fromSpecResidueField y)).dimension,hf⟩

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
