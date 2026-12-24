import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler

/-! The actual binary-polynomial smooth ambient algebra of a map unramified in the chosen two coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

/-- The two literal coordinates of a polynomial étale algebra give its full relative differential basis. -/
def relativeNodeSmoothAmbientBasis
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [Etale (MvPolynomial (Fin 2) R) A] : Basis (Fin 2) A Ω[A⁄R] :=
  ((KaehlerDifferential.mvPolynomialBasis R (Fin 2)).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial (Fin 2) R) A)

/-- The smooth ambient basis consists of the actual differentials of the original two coordinates. -/
theorem relativeNodeSmoothAmbientBasis_apply
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [Etale (MvPolynomial (Fin 2) R) A] (i : Fin 2) :
    relativeNodeSmoothAmbientBasis R A i =
      KaehlerDifferential.D R A (algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X i)) := by
  rw [relativeNodeSmoothAmbientBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
  apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial (Fin 2) R) A).symm.injective
  rw [LinearEquiv.symm_apply_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The genuine standard étale neighborhood of the binary polynomial ring is smooth over the original base. -/
theorem relativeNodeSmoothAmbient_smooth
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [Etale (MvPolynomial (Fin 2) R) A] : Smooth R A :=
  Smooth.comp R (MvPolynomial (Fin 2) R) A

/-- Locally at a point unramified in two chosen coordinates, the original algebra is a quotient of a genuine standard étale ambient binary polynomial algebra. -/
theorem relativeNodeSmoothAmbient_of_isUnramifiedAt
    {R B : Type*} [CommRing R] [CommRing B] [Algebra (MvPolynomial (Fin 2) R) B]
    [FiniteType (MvPolynomial (Fin 2) R) B] (q : Ideal B) [q.IsPrime]
    [IsUnramifiedAt (MvPolynomial (Fin 2) R) q] :
    ∃ f ∉ q, ∃ (P : StandardEtalePair (MvPolynomial (Fin 2) R))
      (φ : P.Ring →ₐ[MvPolynomial (Fin 2) R] Localization.Away f), Function.Surjective φ :=
  IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn q

end WP.AlgebraicGeometry
