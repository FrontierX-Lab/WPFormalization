import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassPuncturedCover

/-! Finite presentation of the actual flat Weierstrass coefficient cover. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R : Type*) [CommRing R]

/-- The original affine power-root map is locally of finite presentation. -/
theorem actualWeierstrassAffineCover_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (actualWeierstrassAffineCover R) :=
  (LocallyOfFinitePresentation.SpecMap_iff
    (CommRingCat.ofHom (algebraMap (WeierstrassCoefficientRing R) (WeierstrassCoverRing R)))).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)

variable [Nontrivial R]

/-- The genuine punctured coefficient cover is finite, faithfully flat,
and locally of finite presentation over the original parameter scheme. -/
theorem actualWeierstrassPuncturedCover_fppf :
    IsFinite (actualWeierstrassPuncturedCover R) ∧ Flat (actualWeierstrassPuncturedCover R) ∧
      Surjective (actualWeierstrassPuncturedCover R) ∧ LocallyOfFinitePresentation (actualWeierstrassPuncturedCover R) := by
  obtain ⟨hFinite, hFlat, hSurjective⟩ := actualWeierstrassPuncturedCover_finite_flat_surjective R
  let : LocallyOfFinitePresentation (actualWeierstrassAffineCover R) :=
    actualWeierstrassAffineCover_locallyOfFinitePresentation R
  exact ⟨hFinite, hFlat, hSurjective, inferInstanceAs (LocallyOfFinitePresentation
    (actualWeierstrassAffineCover R ∣_ actualWeierstrassCoefficientOpen R))⟩

end WP.AlgebraicGeometry.MarkedCurves
