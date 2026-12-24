import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedFieldCurves
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalRelativeTrinionFamily
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian

/-! The actual finite map from a nodal fibre has the original relative
projective line as its target, via the ordered standard trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X : Scheme.{0}} (b : S ⟶ Spec (CommRingCat.of ℂ))

/-- The literal base change of the original relative line is the original
absolute line over the field, with its projection to that same field. -/
def actualOriginalRelativeLineFieldComparison {K : Type} [Field K]
    (q : Spec (CommRingCat.of K) ⟶ S) :
    pullback q (pullback.snd (lineStructureMorphism ℂ) b) ≅ projectiveLine K :=
  (pullbackSymmetry q _).trans
    ((actualGenusZeroTrinionFibre_markedIso_unique
      (originalRelativeTrinionRationalStableFamily b) K q).default.iso)

@[reassoc] theorem actualOriginalRelativeLineFieldComparison_over {K : Type} [Field K]
    (q : Spec (CommRingCat.of K) ⟶ S) :
    (actualOriginalRelativeLineFieldComparison b q).hom ≫ lineStructureMorphism K =
      pullback.fst q (pullback.snd (lineStructureMorphism ℂ) b) := by
  let F := originalRelativeTrinionRationalStableFamily b
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K q).default
  change ((pullbackSymmetry q F.prestable.projection).hom ≫ a.iso.hom) ≫
    lineStructureMorphism K = pullback.fst q F.prestable.projection
  rw [Category.assoc, a.hom_over, pullbackSymmetry_hom_comp_snd]

/-- The finite map to the original relative line comes from the actual given
nodal field fibre and commutes with its exact field structure. -/
theorem exists_actualPrestableFibre_finiteOriginalRelativeLineMap
    {K : Type} [Field K] [IsAlgClosed K] {g : ℕ} (q : Spec (CommRingCat.of K) ⟶ S)
    (p : X ⟶ S) (F : PrestableFieldFibre (pullback.fst q p) g) :
    ∃ f : pullback q p ⟶ pullback q (pullback.snd (lineStructureMorphism ℂ) b),
      IsFinite f ∧ f ≫ pullback.fst q _ = pullback.fst q p := by
  let : IsReduced (pullback q p) := atWorstNodal_isReduced _ F.nodal
  obtain ⟨f, hf, hFin⟩ := exists_actualNodalCurve_finiteProjectiveLineMap (pullback.fst q p) F
  let : IsFinite f := hFin
  let e := actualOriginalRelativeLineFieldComparison b q
  refine ⟨f ≫ e.inv, inferInstance, ?_⟩
  rw [Category.assoc, ← actualOriginalRelativeLineFieldComparison_over b q]
  exact e.inv_hom_id_assoc _ ▸ hf

end WP.AlgebraicGeometry.MarkedCurves
