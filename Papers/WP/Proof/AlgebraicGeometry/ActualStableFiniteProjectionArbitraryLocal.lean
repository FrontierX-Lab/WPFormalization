import Papers.WP.Proof.AlgebraicGeometry.ActualPointedFiniteProjectionAfterLocalCover
import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedStableSmoothPoint

/-! Finite projections on the actual curve of every stable type over a
local complex ground after a faithfully flat local change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S (R : Type) [CommRing R] := Spec (CommRingCat.of R)

private theorem faithfullyFlat_comp {R A B : CommRingCat.{0}}
    (t : Spec A ⟶ Spec R) (b : Spec B ⟶ Spec A)
    (ht : (Spec.preimage t).hom.FaithfullyFlat) (hb : (Spec.preimage b).hom.FaithfullyFlat) :
    (Spec.preimage (b ≫ t)).hom.FaithfullyFlat := by
  have ht' := (flat_and_surjective_SpecMap_iff (Spec.preimage t)).mpr ht
  have hb' := (flat_and_surjective_SpecMap_iff (Spec.preimage b)).mpr hb
  rw [Spec.map_preimage] at ht' hb'
  let : Flat t := ht'.1
  let : Surjective t := ht'.2
  let : Flat b := hb'.1
  let : Surjective b := hb'.2
  rw [← flat_and_surjective_SpecMap_iff, Spec.map_preimage]
  exact ⟨inferInstance, inferInstance⟩

/-- Compose two genuine local covers and transfer the finite projection
through the canonical isomorphism of the two iterated pullbacks. -/
theorem ActualFiniteProjectionAfterLocalCover.trans
    {R T : Type} [CommRing R] [CommRing T] {X : Scheme.{0}}
    (q : X ⟶ S R) (t : S T ⟶ S R) (ht : (Spec.preimage t).hom.FaithfullyFlat)
    (h : ActualFiniteProjectionAfterLocalCover (pullback.snd q t)) :
    ActualFiniteProjectionAfterLocalCover q := by
  obtain ⟨B, hB, b, hb, ρ, e, he, hOver⟩ := h
  let E := iteratedPullbackIso q t b
  let : IsFinite e := he
  refine ⟨B, hB, b ≫ t, faithfullyFlat_comp t b ht hb, ρ, E.inv ≫ e, inferInstance, ?_⟩
  rw [Category.assoc, hOver, ← iteratedPullbackIso_snd q t b]
  exact E.inv_hom_id_assoc _

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] {g n : ℕ}

/-- The unmarked case uses a single auxiliary smooth section, forgotten
after the finite projection is constructed on the same original curve. -/
theorem actualStableFiniteProjectionAfterLocalCover
    (F : StableMarkedCurveFamily (S R) g n) :
    ActualFiniteProjectionAfterLocalCover F.prestable.projection := by
  cases n with
  | succ n => exact actualPointedFiniteProjectionAfterLocalCover F
  | zero =>
    obtain ⟨T, hT, t, ht, G, e, he⟩ := exists_actualStableUnmarked_pointedLocalCover F
    let : IsLocalRing T := hT
    let : Algebra ℂ T := ((Spec.preimage t).hom.comp (algebraMap ℂ R)).toAlgebra
    have H : IsPullback e.hom (pullback.snd F.prestable.projection t)
        G.prestable.projection (𝟙 (Spec T)) :=
      IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
    apply ActualFiniteProjectionAfterLocalCover.trans F.prestable.projection t ht
    exact (actualPointedFiniteProjectionAfterLocalCover G).baseChange H

end WP.AlgebraicGeometry.MarkedCurves
