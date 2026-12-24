import Papers.WP.Proof.AlgebraicGeometry.RelativeStandardEtaleSchemeLift
import Mathlib.RingTheory.Unramified.LocalStructure

/-! A pointed affine étale chart on a quotient lifts after shrinking around the actual source point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe w

namespace WP.AlgebraicGeometry

variable {R S T : Type w} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra.Etale S T]

/-- Every actual source point of an étale affine chart on a quotient admits a smaller Cartesian étale lift. -/
theorem etaleAffineChartLiftAtPoint (h : Function.Surjective (algebraMap R S)) (p : PrimeSpectrum T) :
    ∃ (g : T) (Q : StandardEtalePair R)
      (i : Spec (CommRingCat.of (Localization.Away g)) ⟶ Spec (CommRingCat.of Q.Ring)),
      g ∉ p.asIdeal ∧ Etale (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))))
        (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      ∃ x : Spec (CommRingCat.of (Localization.Away g)), Spec.map
        (CommRingCat.ofHom (algebraMap T (Localization.Away g))) x = p := by
  obtain ⟨g, hg, hStd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := S) p.asIdeal
  let pStd : StandardEtalePresentation S (Localization.Away g) := hStd.nonempty_standardEtalePresentation.some
  obtain ⟨Q, i, hEt, hi⟩ := standardEtaleSchemeChart_lift h pStd
  refine ⟨g, Q, i, hg, hEt, hi, ?_⟩
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap T (Localization.Away g))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact hg
  exact hp

end WP.AlgebraicGeometry
