import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePoleCech

/-! The normalized pole equation on the original two opens. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

/-- The local pole parameter clears the denominator with leading coefficient one. -/
def ActualPrincipalPoleEquation (U V : X.Opens) (t : Γ(X, U)) (d : ℕ)
    (a : Γ(X, U)) (f : Γ(X, V)) : Prop :=
  (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) ^ d *
    actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) f =
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * a)

end WP.AlgebraicGeometry.MarkedCurves
