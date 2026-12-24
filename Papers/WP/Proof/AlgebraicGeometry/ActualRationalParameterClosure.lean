import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The original field-valued parameter points are jointly faithful on their affine closure. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
  (p : ι → A →ₐ[K] K)

/-- The ideal of all original parameter functions vanishing at every selected field point. -/
def actualRationalParameterClosureIdeal : Ideal A :=
  ⨅ i, RingHom.ker (p i).toRingHom

theorem actualRationalParameterClosureIdeal_mem (x : A) :
    x ∈ actualRationalParameterClosureIdeal p ↔ ∀ i, p i x = 0 := by
  simp only [actualRationalParameterClosureIdeal, Ideal.mem_iInf, RingHom.mem_ker]
  rfl

/-- The literal affine parameter closure of the selected field points. -/
abbrev actualRationalParameterClosure := A ⧸ actualRationalParameterClosureIdeal p

/-- An original parameter point, regarded as a point of the same affine closure. -/
def actualRationalParameterClosurePoint (i : ι) :
    actualRationalParameterClosure p →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (p i) fun a ha =>
    (actualRationalParameterClosureIdeal_mem p a).mp ha i

@[simp]
theorem actualRationalParameterClosurePoint_mk (i : ι) (a : A) :
    actualRationalParameterClosurePoint p i
      (Ideal.Quotient.mkₐ K (actualRationalParameterClosureIdeal p) a) = p i a := rfl

/-- The original field-valued tests detect zero in the affine parameter closure. -/
theorem actualRationalParameterClosurePoint_zero (a : actualRationalParameterClosure p)
    (ha : ∀ i, actualRationalParameterClosurePoint p i a = 0) : a = 0 := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((actualRationalParameterClosureIdeal_mem p v).mpr ha)

/-- Passing to the actual affine closure preserves the finite type of the parameters. -/
theorem actualRationalParameterClosure_finiteType [Algebra.FiniteType K A] :
    Algebra.FiniteType K (actualRationalParameterClosure p) := inferInstance

end WP.AlgebraicGeometry.MarkedCurves
