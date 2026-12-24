import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassFiniteCover

/-! The finite flat cover of the actual punctured Weierstrass parameter scheme. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

abbrev WeierstrassCoefficientRing (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

variable (R : Type*) [CommRing R]

abbrev WeierstrassCoverRing := ActualWeierstrassPowerCover
  (MvPolynomial.X (0 : Fin 2) : WeierstrassCoefficientRing R) (MvPolynomial.X (1 : Fin 2))

private def coefficientMap : CommRingCat.of (WeierstrassCoefficientRing R) ⟶
    CommRingCat.of (WeierstrassCoverRing R) := CommRingCat.ofHom (algebraMap _ _)

def actualWeierstrassAffineCover : Spec (CommRingCat.of (WeierstrassCoverRing R)) ⟶
    Spec (CommRingCat.of (WeierstrassCoefficientRing R)) := Spec.map (coefficientMap R)

/-- The genuine parameter open `D(A) ∪ D(B)` of the short Weierstrass family. -/
def actualWeierstrassCoefficientOpen : (Spec (CommRingCat.of (WeierstrassCoefficientRing R))).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2)) ⊔
    PrimeSpectrum.basicOpen (MvPolynomial.X (1 : Fin 2))

def actualWeierstrassCoverFirstRoot : WeierstrassCoverRing R :=
  algebraMap _ _ (AdjoinRoot.root (actualWeierstrassFourthPolynomial
    (MvPolynomial.X (0 : Fin 2) : WeierstrassCoefficientRing R)))

def actualWeierstrassCoverSecondRoot : WeierstrassCoverRing R :=
  AdjoinRoot.root (actualWeierstrassSixthPolynomial
    (MvPolynomial.X (0 : Fin 2) : WeierstrassCoefficientRing R) (MvPolynomial.X (1 : Fin 2)))

/-- Pulling back the punctured parameter plane gives exactly the open where
at least one of the two actual power roots is nonzero. -/
theorem actualWeierstrassAffineCover_preimage_coefficientOpen :
    actualWeierstrassAffineCover R ⁻¹ᵁ actualWeierstrassCoefficientOpen R =
      PrimeSpectrum.basicOpen (actualWeierstrassCoverFirstRoot R) ⊔
        PrimeSpectrum.basicOpen (actualWeierstrassCoverSecondRoot R) := by
  change PrimeSpectrum.basicOpen (algebraMap (WeierstrassCoefficientRing R)
    (WeierstrassCoverRing R) (MvPolynomial.X (0 : Fin 2))) ⊔
      PrimeSpectrum.basicOpen (algebraMap (WeierstrassCoefficientRing R)
        (WeierstrassCoverRing R) (MvPolynomial.X (1 : Fin 2))) = _
  have first := actualWeierstrassPowerCover_fourth
    (MvPolynomial.X (0 : Fin 2) : WeierstrassCoefficientRing R) (MvPolynomial.X (1 : Fin 2))
  have second := actualWeierstrassPowerCover_sixth
    (MvPolynomial.X (0 : Fin 2) : WeierstrassCoefficientRing R) (MvPolynomial.X (1 : Fin 2))
  rw [← first, ← second, PrimeSpectrum.basicOpen_pow _ 4 (by decide),
    PrimeSpectrum.basicOpen_pow _ 6 (by decide)]
  rfl

/-- The actual morphism over the punctured coefficient scheme. -/
def actualWeierstrassPuncturedCover :
    (actualWeierstrassAffineCover R ⁻¹ᵁ actualWeierstrassCoefficientOpen R).toScheme ⟶
      (actualWeierstrassCoefficientOpen R).toScheme :=
  actualWeierstrassAffineCover R ∣_ actualWeierstrassCoefficientOpen R

theorem actualWeierstrassPuncturedCover_isPullback :
    IsPullback (actualWeierstrassPuncturedCover R)
      (actualWeierstrassAffineCover R ⁻¹ᵁ actualWeierstrassCoefficientOpen R).ι
      (actualWeierstrassCoefficientOpen R).ι (actualWeierstrassAffineCover R) :=
  isPullback_morphismRestrict _ _

variable [Nontrivial R]

theorem actualWeierstrassAffineCover_finite_flat_surjective :
    IsFinite (actualWeierstrassAffineCover R) ∧ Flat (actualWeierstrassAffineCover R) ∧
      Surjective (actualWeierstrassAffineCover R) := by
  let basis := actualWeierstrassPowerCover_basis
    (MvPolynomial.X (0 : Fin 2) : WeierstrassCoefficientRing R) (MvPolynomial.X (1 : Fin 2))
  let : Module.Finite (WeierstrassCoefficientRing R) (WeierstrassCoverRing R) :=
    Module.Finite.of_basis basis
  let : Module.Free (WeierstrassCoefficientRing R) (WeierstrassCoverRing R) :=
    Module.Free.of_basis basis
  let : Nontrivial (WeierstrassCoverRing R) := basis.repr.toEquiv.nontrivial
  exact ⟨(IsFinite.SpecMap_iff (coefficientMap R)).2 (RingHom.finite_algebraMap.mpr inferInstance),
    (flat_and_surjective_SpecMap_iff (coefficientMap R)).2
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)⟩

/-- Finiteness, flatness and surjectivity persist on the actual parameter open. -/
theorem actualWeierstrassPuncturedCover_finite_flat_surjective :
    IsFinite (actualWeierstrassPuncturedCover R) ∧ Flat (actualWeierstrassPuncturedCover R) ∧
      Surjective (actualWeierstrassPuncturedCover R) := by
  obtain ⟨hFinite, hFlat, hSurjective⟩ := actualWeierstrassAffineCover_finite_flat_surjective R
  let : IsFinite (actualWeierstrassAffineCover R) := hFinite
  let : Flat (actualWeierstrassAffineCover R) := hFlat
  refine ⟨?_, ?_, MorphismProperty.of_isPullback (P := @Surjective)
    (actualWeierstrassPuncturedCover_isPullback R).flip hSurjective⟩
  · exact inferInstanceAs (IsFinite (actualWeierstrassAffineCover R ∣_ actualWeierstrassCoefficientOpen R))
  · exact inferInstanceAs (Flat (actualWeierstrassAffineCover R ∣_ actualWeierstrassCoefficientOpen R))

end WP.AlgebraicGeometry.MarkedCurves
