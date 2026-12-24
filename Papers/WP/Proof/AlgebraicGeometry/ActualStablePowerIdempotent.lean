import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections
import Mathlib.Data.Matrix.Mul

/-! A chosen finite projective presentation of a degree in the original section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase

/-- The columns span the actual degree on the original base. Their relations on
every affine test, including nonflat tests, are the kernel of the same idempotent. -/
def ActualStablePowerIdempotent (d r : ℕ) (u : Fin r → ringOf F)
    (E : Matrix (Fin r) (Fin r) R) : Prop :=
  E * E = E ∧ (∀ i, u i ∈ grade F (frames F) d) ∧
    Submodule.span R (Set.range u) = grade F (frames F) d ∧
    ∀ (T : Type) [CommRing T] [Algebra R T],
      let G := cartesianStableFamily F (Spec.algebraMap R T)
      let v := fun i => pull F (Spec.algebraMap R T) (u i)
      Submodule.span T (Set.range v) = grade G (frames G) d ∧
        ∀ t : Fin r → T, (∑ i, t i • v i) = 0 ↔ (E.map (algebraMap R T)).mulVec t = 0

/-- All homogeneous pieces above the same bound have scalar-compatible presentations. -/
def ActualStablePowerPresentations (m : ℕ) : Prop :=
  ∀ d, m ≤ d → ∃ r u E, ActualStablePowerIdempotent F d r u E

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
