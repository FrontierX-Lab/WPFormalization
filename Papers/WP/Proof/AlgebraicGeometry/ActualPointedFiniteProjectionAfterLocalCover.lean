import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionLocalCoverChange
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableFiniteCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyFiniteLineAfterLocalCover

/-! Finite projections on the original pointed stable family over an
arbitrary local complex algebra after a faithfully flat local extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves
open ActualFiniteCoefficientStage

private abbrev S (A : Type) [CommRing A] := Spec (CommRingCat.of A)

variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}

set_option maxHeartbeats 1600000 in
-- Pull back the actual Noetherian model at the image of the closed point before lifting.
/-- A Noetherian prestable model of the underlying curve suffices. The
map from the original local ring to its coefficient stage can be nonflat. -/
theorem actualFiniteProjectionAfterLocalCover_of_prestableModel
    {A : Type} [CommRing A] [Algebra ℂ A] [IsNoetherianRing A]
    (G : PointedPrestableFamily (S A) g n)
    {X : Scheme.{0}} (p : X ⟶ S R) (a : S R ⟶ S A)
    (E : X ≅ pullback a G.projection) (he : E.hom ≫ pullback.fst _ _ = p) :
    ActualFiniteProjectionAfterLocalCover p := by
  let x := a (IsLocalRing.closedPoint R)
  let T := (S A).presheaf.stalk x
  let j := (S A).fromSpecStalk x
  let w := Spec.map (Scheme.stalkClosedPointTo a)
  have hw : w ≫ j = a := Scheme.Spec_stalkClosedPointTo_fromSpecStalk a
  let : Algebra ℚ T := ((Spec.preimage j).hom.comp
    ((algebraMap ℂ A).comp (algebraMap ℚ ℂ))).toAlgebra
  let H := cartesianPrestableFamily G j
  have hG : ActualFiniteProjectionAfterLocalCover H.projection := by
    obtain ⟨B, hB, b, _, hff, e, hFin, hOver⟩ :=
      exists_actualPrestableFiniteLine_after_localCover (R := T) H
    exact ⟨B, hB, b, hff, _, e, hFin, hOver⟩
  let i := E.hom ≫ pullback.snd a G.projection
  have h : IsPullback i p G.projection a := by
    apply IsPullback.flip
    exact IsPullback.of_iso_pullback
      ⟨by rw [← he, Category.assoc, pullback.condition, ← Category.assoc]⟩ E he rfl
  have h' : IsPullback i p G.projection (w ≫ j) := by rw [hw]; exact h
  exact hG.baseChange (h'.of_right' (IsPullback.of_hasPullback G.projection j))

/-- For every stable type with a marking, the original local curve
has a finite projection after faithfully flat local change. -/
theorem actualPointedFiniteProjectionAfterLocalCover [Algebra ℂ R]
    (F : StableMarkedCurveFamily (S R) g (n + 1)) :
    ActualFiniteProjectionAfterLocalCover F.prestable.projection := by
  obtain ⟨v, G, E, he, _⟩ := exists_actualPointedPrestableFiniteCoefficientModel R F
  let A := affineFiniteCoefficientAlgebra ℂ R v
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R v
  exact actualFiniteProjectionAfterLocalCover_of_prestableModel (A := A) G
    F.prestable.projection (baseMap ℂ R v) E he

end WP.AlgebraicGeometry.MarkedCurves
