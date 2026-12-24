import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial

/-! A full basis of differentials on a smooth ambient algebra supplies genuine étale coordinates. -/

noncomputable section
set_option autoImplicit false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

universe u v w

/-- An isomorphism on the actual relative differential module over a formally smooth target makes the intervening map formally étale. -/
theorem relativeNodeFormallyEtale_of_differentialBijective
    (R : Type u) (P : Type v) (A : Type w)
    [CommRing R] [CommRing P] [CommRing A] [Algebra R P]
    [Algebra R A] [Algebra P A] [IsScalarTower R P A] [FormallySmooth R A]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R P A)) :
    FormallyEtale P A := by
  have hOmega (z : Ω[A⁄P]) : z = 0 := by
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective R P A z
    obtain ⟨x, rfl⟩ := h.2 y
    exact (KaehlerDifferential.exact_mapBaseChange_map R P A _).mpr ⟨x, rfl⟩
  have hDelta (x : H1Cotangent P A) : H1Cotangent.δ R P A x = 0 := by
    apply h.1
    rw [map_zero]
    exact (H1Cotangent.exact_δ_mapBaseChange R P A _).mpr ⟨x, rfl⟩
  have hH1 (x : H1Cotangent P A) : x = 0 := by
    obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ R P A x).mp (hDelta x)
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨⟨fun x y => (hOmega x).trans (hOmega y).symm⟩,
    ⟨fun x y => (hH1 x).trans (hH1 y).symm⟩⟩

set_option maxHeartbeats 500000 in
/-- A full basis of exact coordinate differentials on a formally smooth algebra gives formal étaleness over the polynomial coordinates. -/
theorem relativeNodeFormallyEtaleCoordinates_of_basis
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [FormallySmooth R A]
    (coord : ι → A) (b : Basis ι A Ω[A⁄R])
    (hBasis : ∀ i, b i = KaehlerDifferential.D R A (coord i)) :
    letI : Algebra (MvPolynomial ι R) A := (MvPolynomial.aeval coord).toRingHom.toAlgebra
    FormallyEtale (MvPolynomial ι R) A := by
  let P := MvPolynomial ι R
  let : Algebra P A := (MvPolynomial.aeval coord).toRingHom.toAlgebra
  let : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun c =>
    ((MvPolynomial.aeval coord).commutes c).symm
  let b' := (KaehlerDifferential.mvPolynomialBasis R ι).baseChange A
  let e := b'.equiv b (Equiv.refl ι)
  have he : KaehlerDifferential.mapBaseChange R P A = e.toLinearMap := by
    apply b'.ext
    intro i
    change KaehlerDifferential.mapBaseChange R P A
      (((KaehlerDifferential.mvPolynomialBasis R ι).baseChange A) i) = e (b' i)
    rw [show e (b' i) = b i from b'.equiv_apply i b (Equiv.refl ι),
      Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hBasis]
    congr 1
    exact MvPolynomial.aeval_X coord i
  apply relativeNodeFormallyEtale_of_differentialBijective R P A
  rw [he]
  exact e.bijective

/-- On a smooth algebra, regular coordinate functions whose differentials give the full ambient basis define an actual étale map from the polynomial coordinates. -/
theorem relativeNodeEtaleCoordinates_of_basis
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Finite ι] [Smooth R A]
    (coord : ι → A) (b : Basis ι A Ω[A⁄R])
    (hBasis : ∀ i, b i = KaehlerDifferential.D R A (coord i)) :
    letI : Algebra (MvPolynomial ι R) A := (MvPolynomial.aeval coord).toRingHom.toAlgebra
    Etale (MvPolynomial ι R) A := by
  let P := MvPolynomial ι R
  let : Algebra P A := (MvPolynomial.aeval coord).toRingHom.toAlgebra
  let : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun c =>
    ((MvPolynomial.aeval coord).commutes c).symm
  exact ⟨relativeNodeFormallyEtaleCoordinates_of_basis coord b hBasis,
    FinitePresentation.of_restrict_scalars_finitePresentation R P A⟩

end WP.AlgebraicGeometry
