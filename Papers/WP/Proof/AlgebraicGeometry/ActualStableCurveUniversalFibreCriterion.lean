import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualFinitelyPresentedRelativeClosedFibreIso

/-! The remaining geometric comparison can be an ordinary map. It suffices
to check invertibility on the residue curves of each affine test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) [Y.base.IsSeparated]
    (X : markedOverCurve h Y)

private abbrev D := diagonalExpansion h Y
private abbrev t := retainedTest h Y X

/-- The pullback of the expanded diagonal, taken over the actual test
picked out by the given marked family. -/
abbrev universalExpansionModel :=
  cartesianStableFamily (D h Y).left.family (t h Y X)

/-- The contraction of that model to the same fixed total curve. -/
def universalExpansionModelMap :
    (universalExpansionModel h Y X).prestable.curve ⟶ Y.family.prestable.curve :=
  pullback.fst (D h Y).left.family.prestable.projection (t h Y X) ≫
    retainedContraction h Y (D h Y)

variable [IsAffine X.left.base]

private abbrev b := X.left.base.isoSpec.hom
private abbrev q := (universalExpansionModel h Y X).prestable.projection

/-- A comparison of schemes on an affine test, respecting the base, the
one mark and the original contraction, invertible on each residue fibre. -/
def hasUniversalFibreComparison : Prop :=
  ∃ f : X.left.family.prestable.curve ⟶ (universalExpansionModel h Y X).prestable.curve,
    f ≫ q h Y X = X.left.family.prestable.projection ∧
    X.left.family.prestable.marks 0 ≫ f = (universalExpansionModel h Y X).prestable.marks 0 ∧
    f ≫ universalExpansionModelMap h Y X = retainedContraction h Y X ∧
    ∀ z, IsIso (actualRelativeFibreMap f
      (rfl : f ≫ (q h Y X ≫ b h Y X) = f ≫ (q h Y X ≫ b h Y X)) z)

/-- No inverse morphism on a nonreduced test needs to be constructed. -/
theorem diagonalExpansionImage_iff_fibreComparison :
    diagonalExpansionImage h Y X ↔ hasUniversalFibreComparison h Y X := by
  rw [diagonalExpansionImage_iff_comparison]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.iso.hom, e.hom_over, e.marks 0, he, ?_⟩
    intro z
    rw [← actualBaseChangedRelativeMap_fromSpecResidueField]
    exact (isPullback_actualBaseChangedRelativeMap _ _ _).isIso_fst_of_isIso inferInstance
  · rintro ⟨f, hp, hm, hc, hf⟩
    let _ : IsProper (q h Y X) := (universalExpansionModel h Y X).prestable.proper
    let _ : IsProper X.left.family.prestable.projection := X.left.family.prestable.proper
    let _ : Flat X.left.family.prestable.projection := X.left.family.prestable.flat
    let _ : LocallyOfFinitePresentation X.left.family.prestable.projection :=
      X.left.family.prestable.lfp
    let _ : IsProper (f ≫ q h Y X ≫ b h Y X) := by rw [← Category.assoc, hp]; infer_instance
    let _ : Flat (f ≫ q h Y X ≫ b h Y X) := by rw [← Category.assoc, hp]; infer_instance
    let _ : LocallyOfFinitePresentation (f ≫ q h Y X ≫ b h Y X) := by
      rw [← Category.assoc, hp]
      infer_instance
    let _ : IsIso f := actualProperRelativeMap_isIso_of_fibreIsos f (q h Y X ≫ b h Y X) hf
    exact ⟨⟨asIso f, hp, fun i => by rw [Subsingleton.elim i 0]; exact hm⟩, hc⟩

/-- Exact geometric criterion for the whole category, with only a forward map
on each exceptional affine test and isomorphisms on its residue curves. -/
theorem universalPointFunctor_isEquivalence_iff_fibreComparison :
    (universalPointFunctor h Y).IsEquivalence ↔
      ∀ (W : markedOverCurve h Y) [IsAffine W.left.base],
        ¬IsIso ((forgetContraction h).app W.left) → hasUniversalFibreComparison h Y W := by
  rw [universalPointFunctor_isEquivalence_iff_affine_exceptional]
  constructor
  · intro H W _ hw
    exact (diagonalExpansionImage_iff_fibreComparison h Y W).mp (H W inferInstance hw)
  · intro H W hW hw
    exact (diagonalExpansionImage_iff_fibreComparison h Y W).mpr (H W hw)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
