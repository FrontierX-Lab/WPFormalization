import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveSmoothSectionCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRecoverSmoothSection
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocusOpen
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! Over the open of unmarked stability the forgetful functor with the retained
section realizes the smooth part of the universal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g : ℕ) := StableMarkedFamilyOver S g 1
private abbrev W (g : ℕ) := StableCurveWithSection S g

/-- Every base point belongs to the original open of unmarked stability. -/
def stableWithoutMark (g : ℕ) : ObjectProperty (M g) :=
  fun F => ∀ x : F.base, x ∈ actualForgetOnlyMarkStableLocus F.family

/-- The section factors through an open of the actual family smooth over the base. -/
def hasSmoothSection (g : ℕ) : ObjectProperty (W g) :=
  fun X => Nonempty (SmoothSectionNeighbourhood X.family.family.prestable.projection X.point)

variable {g : ℕ} (h : 2 < 2 * g)

private abbrev p (F : M g) := F.family.prestable.projection
private abbrev A (F : M g) := actualPointedPrestableForgetLast (n := 0) F.family.prestable
private abbrev empty {T Y : Scheme.{0}} (_ : Y ⟶ T) : Fin 0 → (T ⟶ Y) := Fin.elim0

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4400000 in
-- The two presentations of the empty list of sections have the same automorphisms.
private theorem unchanged_iff (F : M g) :
    stableWithoutMark g F ↔ IsIso ((forgetContraction h).app F) := by
  refine Iff.trans ?_ (actualForgetOnlyMarkCanonicalGlued_isIso_iff F.ground F.family h).symm
  constructor
  · intro H K _ _ y
    have he : fibreMarks (A F) y = empty (pullback.snd (p F) y) :=
      funext fun i => Fin.elim0 i
    have hf := H (y (IsLocalRing.closedPoint K)) K y rfl
    rw [he] at hf
    exact hf
  · intro H x K _ _ y _
    have he : fibreMarks (A F) y = empty (pullback.snd (p F) y) :=
      funext fun i => Fin.elim0 i
    rw [he]
    exact H K y

/-- This is the restriction of the actual contraction functor. -/
def smoothUniversalFunctor :
    (stableWithoutMark g).FullSubcategory ⥤ (hasSmoothSection g).FullSubcategory :=
  (hasSmoothSection g).lift ((stableWithoutMark g).ι ⋙ retainPoint h)
    (fun F => (retainPoint_smooth_iff_isIso h F.obj).mpr ((unchanged_iff h F.obj).mp F.property))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 5900000 in
-- Marking the smooth section gives essential surjectivity over the original base.
/-- Full faithfulness concerns all Cartesian maps of families over varying test schemes. -/
theorem smoothUniversalFunctor_isEquivalence : (smoothUniversalFunctor h).IsEquivalence where
  faithful := by
    constructor
    intro F G a b he
    apply ObjectProperty.hom_ext
    apply (retainPoint_bijective h ((unchanged_iff h F.obj).mp F.property)
      ((unchanged_iff h G.obj).mp G.property)).injective
    exact congrArg (fun u : (smoothUniversalFunctor h).obj F ⟶
      (smoothUniversalFunctor h).obj G => u.hom) he
  full := by
    constructor
    intro F G a
    obtain ⟨b, hb⟩ := (retainPoint_bijective h ((unchanged_iff h F.obj).mp F.property)
      ((unchanged_iff h G.obj).mp G.property)).surjective a.hom
    exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ hb⟩
  essSurj := by
    constructor
    intro X
    obtain ⟨H⟩ := X.property
    let F := X.obj.markSmooth H
    have hs : stableWithoutMark g F :=
      (unchanged_iff h F).mpr (X.obj.markSmooth_contraction_isIso h H)
    exact ⟨⟨F, hs⟩, ⟨(hasSmoothSection g).isoMk (X.obj.recoverSmoothSection h H).symm⟩⟩

/-- Equivalence between the unchanged open and the smooth universal curve. -/
def smoothUniversalEquivalence :
    (stableWithoutMark g).FullSubcategory ≌ (hasSmoothSection g).FullSubcategory :=
  letI := smoothUniversalFunctor_isEquivalence h
  (smoothUniversalFunctor h).asEquivalence

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
