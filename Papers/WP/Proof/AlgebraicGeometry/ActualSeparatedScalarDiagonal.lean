import Papers.WP.Proof.AlgebraicGeometry.ActualScalarPullback
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! The actual scalar extension of a diagonal is the diagonal of the
actual scalar-extended scheme, with its literal ambient pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X : Scheme.{0}} (s : T ⟶ S) (p : X ⟶ S)

private abbrev f := pullback.fst p p
private abbrev g := pullback.snd p p
private abbrev ground := f p ≫ p
private abbrev diag := pullback.diagonal p
private abbrev first := actualScalarChartMap s p (ground p) (f p) rfl
private abbrev second := actualScalarChartMap s p (ground p) (g p) pullback.condition.symm
private abbrev toScalar := actualScalarChartMap s (𝟙 _) p p (Category.comp_id _)
private abbrev delta := actualScalarChartMap s (ground p) p (diag p)
  (by rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp])

private theorem actualScalarDiagonal_ambient_isPullback :
    IsPullback (first s p) (second s p) (pullback.fst s p) (pullback.fst s p) := by
  let H := actualScalarPullback_isPullback s (𝟙 S) p p (ground p)
    (IsPullback.of_hasPullback p p) (Category.comp_id _) (Category.comp_id _) rfl
    pullback.condition.symm
  let e := asIso (pullback.fst s (𝟙 S))
  exact H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp)
    ((actualScalarChartMap_fst s (𝟙 S) p p (Category.comp_id _)).trans
      (Category.id_comp _).symm)
    ((actualScalarChartMap_fst s (𝟙 S) p p (Category.comp_id _)).trans
      (Category.id_comp _).symm)

/-- The exact finite-stage diagonal comparison tests separatedness on
the scalar extension of the original diagonal immersion. -/
theorem actualScalarDiagonal_isClosedImmersion_iff :
    IsClosedImmersion (pullback.fst (pullback.snd s (ground p)) (diag p)) ↔
      IsSeparated (pullback.fst s p) := by
  let B := actualScalarDiagonal_ambient_isPullback s p
  let L := actualScalarChartMap_isPullback s (ground p) p (diag p)
    (by rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp])
  have hDiag : delta s p ≫ B.isoPullback.hom = pullback.diagonal (pullback.fst s p) := by
    apply pullback.hom_ext
    · rw [Category.assoc, B.isoPullback_hom_fst, pullback.diagonal_fst]
      apply pullback.hom_ext
      · simp only [delta, first, Category.assoc, actualScalarChartMap_fst, Category.id_comp]
      · simp only [delta, first, Category.assoc, actualScalarChartMap_snd_assoc,
          actualScalarChartMap_snd, pullback.diagonal_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, B.isoPullback_hom_snd, pullback.diagonal_snd]
      apply pullback.hom_ext
      · simp only [delta, second, Category.assoc, actualScalarChartMap_fst, Category.id_comp]
      · simp only [delta, second, Category.assoc, actualScalarChartMap_snd_assoc,
          actualScalarChartMap_snd, pullback.diagonal_snd, Category.comp_id, Category.id_comp]
  have h₁ : IsClosedImmersion (pullback.fst (pullback.snd s (ground p)) (diag p)) ↔
      IsClosedImmersion (delta s p) := by
    rw [← show L.isoPullback.hom ≫ pullback.fst (pullback.snd s (ground p)) (diag p) =
      delta s p from L.isoPullback_hom_fst]
    exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      L.isoPullback.hom _).symm
  have h₂ : IsClosedImmersion (delta s p) ↔
      IsClosedImmersion (pullback.diagonal (pullback.fst s p)) := by
    rw [← hDiag]
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion
      (delta s p) B.isoPullback.hom).symm
  exact h₁.trans (h₂.trans (isSeparated_iff _).symm)

end WP.AlgebraicGeometry.MarkedCurves
