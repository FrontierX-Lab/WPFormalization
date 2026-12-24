import Papers.WP.Proof.AlgebraicGeometry.ActualStableForgetPointRepresentation

/-! Properness, flatness, and relative dimension of stabilization on every
representing scheme and every scheme base change of a representative. -/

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

variable (Y : M g 0) (Z : markedOverCurve h Y)

private abbrev p := Y.family.prestable.projection
private abbrev q := Z.hom.baseMap

/-- The relative representative of stabilization is the actual stable curve
under the map that evaluates the retained marked point. -/
theorem forgetPoint_terminal_isPullback (hZ : IsTerminal Z) :
    IsPullback (retainedTest h Y Z) (q h Y Z) (p Y) (𝟙 Y.base) := by
  let e := hZ.uniqueUpToIso (forgetPointRepresentative_terminal h Y)
  let A := CostructuredArrow.proj (forgetPoint h) Y ⋙ baseFunctor S g 1
  let _ : IsIso (retainedTest h Y Z) := by
    rw [← forgetPointRepresentative_base h Y e.hom]
    exact inferInstanceAs (IsIso (A.map e.hom))
  exact IsPullback.of_horiz_isIso
    ⟨(retainedTest_projection h Y Z).trans (Category.comp_id _).symm⟩

/-- Every representing projection has the actual geometric fibre of a stable curve.
The fibre includes the nodal condition and the native cohomological genus. -/
theorem forgetPoint_terminal_fieldFibre (hZ : IsTerminal Z)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ Y.base) :
    PrestableFieldFibre (pullback.snd (q h Y Z) y) g := by
  have H := (IsPullback.of_hasPullback (q h Y Z) y).paste_horiz
    (forgetPoint_terminal_isPullback h Y Z hZ)
  rw [Category.comp_id] at H
  exact prestableFieldFibre_of_iso (Y.family.prestable.geometricFibres K y)
    H.isoPullback H.isoPullback_hom_snd

/-- The assertions hold for any representative, independent of a chosen universal family. -/
theorem forgetPoint_terminal_geometry (hZ : IsTerminal Z) :
    IsProper (q h Y Z) ∧ Flat (q h Y Z) ∧ LocallyOfFinitePresentation (q h Y Z) ∧
      GeometricallyConnected (q h Y Z) ∧ GeometricallyReduced (q h Y Z) ∧
      ∀ y : Y.base, topologicalKrullDim ↥((q h Y Z).fiber y) = 1 := by
  have H := forgetPoint_terminal_isPullback h Y Z hZ
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) H Y.family.prestable.proper,
    MorphismProperty.of_isPullback (P := @Flat) H Y.family.prestable.flat,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) H Y.family.prestable.lfp,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H Y.family.prestable.connected,
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) H Y.family.prestable.reduced,
    fun y => (forgetPoint_terminal_fieldFibre h Y Z hZ (Y.base.fromSpecResidueField y)).dimension⟩

/-- The one-point stabilization morphism is relatively representable by a proper,
flat, locally finitely presented family of geometrically connected reduced curves. -/
theorem forgetPoint_representable_proper_flat :
    ∃ W : CostructuredArrow (forgetPoint h) Y, Nonempty (IsTerminal W) ∧
      IsProper W.hom.baseMap ∧ Flat W.hom.baseMap ∧ LocallyOfFinitePresentation W.hom.baseMap ∧
      GeometricallyConnected W.hom.baseMap ∧ GeometricallyReduced W.hom.baseMap ∧
      ∀ y : Y.base, topologicalKrullDim ↥(W.hom.baseMap.fiber y) = 1 :=
  ⟨forgetPointRepresentative h Y, ⟨forgetPointRepresentative_terminal h Y⟩,
    forgetPoint_terminal_geometry h Y _ (forgetPointRepresentative_terminal h Y)⟩

variable {B : Scheme.{0}} (u : B ⟶ Y.base)

/-- Geometric fibres after arbitrary scheme base change retain the same nodal
and genus properties, even on base schemes outside the original test category. -/
theorem forgetPoint_terminal_pullback_fieldFibre (hZ : IsTerminal Z)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ B) :
    PrestableFieldFibre (pullback.snd (pullback.snd (q h Y Z) u) y) g :=
  prestableFieldFibre_of_iso (forgetPoint_terminal_fieldFibre h Y Z hZ (y ≫ u))
    (iteratedPullbackIso (q h Y Z) u y) (iteratedPullbackIso_snd _ _ _)

/-- Properness, flatness, and relative dimension one persist after every scheme base change. -/
theorem forgetPoint_terminal_pullback_geometry (hZ : IsTerminal Z) :
    IsProper (pullback.snd (q h Y Z) u) ∧ Flat (pullback.snd (q h Y Z) u) ∧
      LocallyOfFinitePresentation (pullback.snd (q h Y Z) u) ∧
      GeometricallyConnected (pullback.snd (q h Y Z) u) ∧
      GeometricallyReduced (pullback.snd (q h Y Z) u) ∧
      ∀ y : B, topologicalKrullDim ↥((pullback.snd (q h Y Z) u).fiber y) = 1 := by
  obtain ⟨hp,hf,hl,hc,hr,_⟩ := forgetPoint_terminal_geometry h Y Z hZ
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,fun y =>
    (forgetPoint_terminal_pullback_fieldFibre h Y Z u hZ (B.fromSpecResidueField y)).dimension⟩

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
