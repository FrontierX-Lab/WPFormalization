import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledFrameSectionImage
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledMarkedFrameSections
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFramePasting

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

theorem direct_inv_fst :
    pullback.fst (cartesianStableFamily F p).prestable.projection t ≫
        pullback.fst F.prestable.projection p =
      (direct F p t).hom.iso.inv ≫ pullback.fst F.prestable.projection (t ≫ p) :=
  (iteratedPullbackIso_fst F.prestable.projection p t).symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne
