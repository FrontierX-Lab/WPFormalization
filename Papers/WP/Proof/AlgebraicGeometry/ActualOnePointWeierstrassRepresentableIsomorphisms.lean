import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassNormalizedMarkedArrows
import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassRescaleCoordinateRing

/-! The two coefficient equations represent the original marked cubic isomorphisms. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (A B A' B' : R)

/-- The original affine rescaling algebra represents the marked cubic isomorphisms
between the two original scalar-changed coefficient pairs. -/
def actualWeierstrassRescaleCoordinateRing_markedIsoEquiv
    (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S)) :
    (actualWeierstrassRescaleCoordinateRing A B A' B' →ₐ[R] S) ≃
      MarkedCubicIso S (algebraMap R S A) (algebraMap R S B) (algebraMap R S A')
        (algebraMap R S B') :=
  (actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B').trans
    (markedCubicIso_weightedUnitsEquiv h₂ h₃).symm

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
