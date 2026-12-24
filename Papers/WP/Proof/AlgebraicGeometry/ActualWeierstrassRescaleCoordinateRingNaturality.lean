import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassRescaleCoordinateRing

/-! Scalar naturality of the original Laurent coefficient ring's weighted unit points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  (A B A' B' : R)

private abbrev Q := actualWeierstrassRescaleCoordinateRing A B A' B'

private abbrev π := Ideal.Quotient.mkₐ R (actualWeierstrassRescaleIdeal A B A' B')

/-- The weighted unit is the evaluation of the actual Laurent generator in the quotient. -/
theorem actualWeierstrassRescaleCoordinateRing_homEquiv_unit_value
    (f : Q A B A' B' →ₐ[R] S) :
    ((actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f).val : S) =
      f (π A B A' B' (LaurentPolynomial.T 1)) := by
  change f (π A B A' B' (↑(LaurentPolynomial.isUnit_T (R := R) 1).unit)) =
    f (π A B A' B' (LaurentPolynomial.T 1))
  exact congrArg (fun x => f (π A B A' B' x))
    (IsUnit.unit_spec (LaurentPolynomial.isUnit_T (R := R) 1))

/-- The actual weighted equations are preserved by a morphism of scalar algebras. -/
def actualWeierstrassWeightedUnits_map (g : S →ₐ[R] T)
    (x : ActualWeierstrassWeightedUnits (S := S) A B A' B') :
    ActualWeierstrassWeightedUnits (S := T) A B A' B' := by
  refine ⟨x.val.map g.toMonoidHom, ?_, ?_⟩
  · change g (x.val : S) ^ 4 * algebraMap R T A = algebraMap R T A'
    have h := congrArg g x.property.1
    rw [map_mul, map_pow, g.commutes A, g.commutes A'] at h
    exact h
  · change g (x.val : S) ^ 6 * algebraMap R T B = algebraMap R T B'
    have h := congrArg g x.property.2
    rw [map_mul, map_pow, g.commutes B, g.commutes B'] at h
    exact h

/-- Algebra points of the true affine isomorphism ring read the same weighted unit
before and after any morphism of affine scalar algebras. -/
theorem actualWeierstrassRescaleCoordinateRing_homEquiv_naturality
    (g : S →ₐ[R] T) (f : Q A B A' B' →ₐ[R] S) :
    actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' (g.comp f) =
      actualWeierstrassWeightedUnits_map A B A' B' g
        (actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f) := by
  apply Subtype.ext
  apply Units.ext
  change ((actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' (g.comp f)).val : T) =
    g ((actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f).val : S)
  calc
    ((actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' (g.comp f)).val : T) =
        (g.comp f) (π A B A' B' (LaurentPolynomial.T 1)) :=
      actualWeierstrassRescaleCoordinateRing_homEquiv_unit_value A B A' B' (g.comp f)
    _ = g ((actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f).val : S) :=
      congrArg g (actualWeierstrassRescaleCoordinateRing_homEquiv_unit_value A B A' B' f).symm

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
