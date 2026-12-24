import Papers.WP.Proof.AlgebraicGeometry.ActualSeparatedScalarDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageProperOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageProperSurjectiveCover
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Separatedness of the actual scalar extension descends through the
open image of the original diagonal in its proper schematic closure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S X : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

include hq

/-- If the original scalar extension of an actual Noetherian model is
separated, its projection is separated after a finite refinement. -/
theorem exists_actualSeparatedFiniteStage_scalarModel
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, IsNoetherian (D.obj i)] [CompactSpace ↥c.pt]
    (hc : IsLimit c) [IsNoetherian X] (p : X ⟶ S) [LocallyOfFiniteType p]
    [IsSeparated (pullback.fst q p)] :
    ∃ k : I, IsSeparated (pullback.fst (t.app k) p) := by
  let h := pullback.fst p p ≫ p
  let E := actualBaseChangedAffineTransitionDiagram D t h
  let t' := actualBaseChangedAffineTransitionDiagram_snd D t h
  let L := actualBaseChangedAffineTransitionCone D t h c q hq
  let q' := pullback.snd q h
  have hq' (k : I) : L.π.app k ≫ t'.app k = q' := pullback.lift_snd _ _ _
  let hL := actualBaseChangedAffineTransitionCone_isLimit D t h c q hq hc
  have _ : QuasiCompact h := inferInstanceAs (QuasiCompact (pullback.fst p p ≫ p))
  have _ : LocallyOfFiniteType h := inferInstanceAs (LocallyOfFiniteType (pullback.fst p p ≫ p))
  have _ (k : I) : IsNoetherian (E.obj k) := by
    have _ : CompactSpace ↥(pullback (t.app k) h) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app k) h)
    exact (show IsNoetherian (pullback (t.app k) h) from {})
  have _ : CompactSpace ↥L.pt := QuasiCompact.compactSpace_of_compactSpace (pullback.fst q h)
  have _ {i j : I} (v : i ⟶ j) : IsAffineHom (E.map v) :=
    inferInstanceAs (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t h).map v))
  let d := pullback.diagonal p
  let a := d.toImage
  let b := d.imageι
  let W := a.opensRange
  have hab : a ≫ b = d := Scheme.Hom.toImage_imageι d
  have _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.diagonal p).toImage)
  have _ : IsProper b := inferInstanceAs (IsProper (pullback.diagonal p).imageι)
  have _ : IsClosedImmersion (pullback.fst q' d) :=
    (actualScalarDiagonal_isClosedImmersion_iff q p).mpr inferInstance
  have _ : IsProper ((pullback.snd q' b ⁻¹ᵁ W).ι ≫ pullback.fst q' b) :=
    (actualScalarOpenAmbient_property_iff q' b d a hab @IsProper).mpr inferInstance
  obtain ⟨k, hk⟩ := exists_actualFiniteStageProperOpen E t' L q' hq' b W hL
  have H : IsProper (pullback.fst (pullback.snd (t.app k) h) d) :=
    (actualScalarOpenAmbient_property_iff (t'.app k) b d a hab @IsProper).mp hk
  have _ : Mono (pullback.fst (pullback.snd (t.app k) h) d) :=
    inferInstanceAs (Mono (pullback.fst (pullback.snd (t.app k) h) (pullback.diagonal p)))
  exact ⟨k, (actualScalarDiagonal_isClosedImmersion_iff (t.app k) p).mp
    ((IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨H, inferInstance⟩)⟩

end WP.AlgebraicGeometry.MarkedCurves
