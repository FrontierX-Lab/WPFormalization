import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDirectProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledFrameSectionImage
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledMarkedFrameSections
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionImagePasting

/-! The induced marked cotangent frames are compatible with iterated base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.IntrinsicConormalMatching.Coherence

variable {S : Scheme.{0}} {g n : ℕ} {R T : Type} [CommRing R] [CommRing T]
    (F : StableMarkedCurveFamily S g n) (p : Spec (CommRingCat.of R) ⟶ S)
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (i : Fin n) (r : unit S ≅ markedCotangent F i)

theorem pulledFrame_direct :
    pulledFrame F (t ≫ p) i r ≪≫ stableMarkedCotangent_iso (direct F p t).hom i =
      pulledFrame (cartesianStableFamily F p) t i (pulledFrame F p i r) := by
  apply Iso.ext
  simp only [Iso.trans_hom, pulledFrame_hom, stable_iso_hom, framePullback_hom]
  exact pasted_sectionImage (F.prestable.marks i)
    ((cartesianStableFamily F p).prestable.marks i)
    ((cartesianStableFamily F (t ≫ p)).prestable.marks i)
    ((cartesianStableFamily (cartesianStableFamily F p) t).prestable.marks i)
    p t (pullback.fst F.prestable.projection p)
    (pullback.fst (cartesianStableFamily F p).prestable.projection t)
    (pullback.fst F.prestable.projection (t ≫ p)) (direct F p t).hom.iso.inv
    (cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq i)
    (cartesianMarks_fst (cartesianStableFamily F p).prestable.projection t
      (cartesianStableFamily F p).prestable.marks
      (cartesianStableFamily F p).prestable.section_eq i)
    (cartesianMarks_fst F.prestable.projection (t ≫ p) F.prestable.marks F.prestable.section_eq i)
    (((direct F p t).hom.symm.marks i).trans (Category.id_comp _).symm)
    (direct_inv_fst F p t) r

end WP.AlgebraicGeometry.MarkedCurves.Deligne
