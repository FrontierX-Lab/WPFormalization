import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-! A commuting square on local spectra with the chosen point in the image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The two localizations are at corresponding primes. The horizontal arrow on the
local spectra is induced by the original ring homomorphism, without a flatness assumption. -/
theorem actualLocalRingSquareAtPrime {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    (t : PrimeSpectrum K) :
    let r := PrimeSpectrum.comap (algebraMap R K) t
    let A := Localization.AtPrime r.asIdeal
    let L := Localization.AtPrime t.asIdeal
    let i := Spec.algebraMap K L
    Flat i ∧ IsPreimmersion i ∧ t ∈ Set.range i ∧
      ∃ f : A →+* L, Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R A =
        i ≫ Spec.algebraMap R K := by
  let r := PrimeSpectrum.comap (algebraMap R K) t
  let A := Localization.AtPrime r.asIdeal
  let L := Localization.AtPrime t.asIdeal
  let f : A →+* L := Localization.localRingHom r.asIdeal t.asIdeal (algebraMap R K) rfl
  refine ⟨Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat L t.asIdeal.primeCompl)),
    IsPreimmersion.of_isLocalization t.asIdeal.primeCompl, ⟨IsLocalRing.closedPoint L, ?_⟩, f, ?_⟩
  · exact PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := t.asIdeal))
  · have hf : f.comp (algebraMap R A) = (algebraMap K L).comp (algebraMap R K) := by
      ext x
      exact Localization.localRingHom_to_map r.asIdeal t.asIdeal (algebraMap R K) rfl x
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun u : R →+* L => Spec.map (CommRingCat.ofHom u)) hf

end WP.AlgebraicGeometry.MarkedCurves
