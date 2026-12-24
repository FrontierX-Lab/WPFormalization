import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cohomology of a parity differential algebra

The parity automorphism records the sign in the graded Leibniz rule on the total
algebra. These are standard algebraic data, not an asserted de Rham or DM instance.
The quotient and its multiplication are constructed below from actual cycles and
actual differential images; no cohomology operations are fields of the input.
-/
noncomputable section
namespace WP.Geometry.Cohomology

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- The total algebra of a parity-graded differential algebra. -/
structure ParityDifferential where
  parity : A ≃ₐ[R] A
  parity_involutive : Function.Involutive parity
  d : A →ₗ[R] A
  square_zero : ∀ a, d (d a) = 0
  odd : ∀ a, d (parity a) = -parity (d a)
  leibniz : ∀ a b, d (a * b) = d a * b + parity a * d b

namespace ParityDifferential
variable {R A} (D : ParityDifferential R A)

@[simp] theorem d_one : D.d 1 = 0 := by
  have h := D.leibniz 1 1
  simp only [one_mul, mul_one, map_one] at h
  exact (add_eq_left.mp h.symm)

@[simp] theorem d_algebraMap (r : R) : D.d (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.d_one, smul_zero]

/-- Closed total elements, with the inherited multiplication. -/
def cycles : Subalgebra R A where
  carrier := {a | D.d a = 0}
  zero_mem' := map_zero D.d
  one_mem' := D.d_one
  add_mem' ha hb := by
    change D.d (_ + _) = 0
    rw [map_add, ha, hb, add_zero]
  mul_mem' ha hb := by
    change D.d (_ * _) = 0
    rw [D.leibniz, ha, hb, zero_mul, mul_zero, add_zero]
  algebraMap_mem' := D.d_algebraMap

@[simp] theorem mem_cycles (a : A) : a ∈ D.cycles ↔ D.d a = 0 := Iff.rfl

/-- Every exact element is closed; this is the actual image of the differential. -/
def boundary (a : A) : D.cycles := ⟨D.d a, D.square_zero a⟩

theorem parity_closed {a : A} (ha : D.d a = 0) : D.d (D.parity a) = 0 := by
  rw [D.odd, ha, map_zero, neg_zero]

/-- Exact closed elements form a left ideal. The witness for `a * d b` is
`parity a * b`, which is where the graded sign is essential. -/
def boundaries : Ideal D.cycles where
  carrier := {a | ∃ b : A, D.d b = a.val}
  zero_mem' := ⟨0, map_zero D.d⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by change D.d (x + y) = a.val + b.val; rw [map_add, hx, hy]⟩
  smul_mem' := by
    rintro a b ⟨y, hy⟩
    refine ⟨D.parity a.val * y, ?_⟩
    rw [D.leibniz, D.parity_closed a.property, zero_mul,
      D.parity_involutive, zero_add, hy]
    rfl

@[simp] theorem mem_boundaries (a : D.cycles) :
    a ∈ D.boundaries ↔ ∃ b : A, D.d b = a.val := Iff.rfl

/-- Multiplication on the other side also preserves exactness. -/
instance boundaries_twoSided : D.boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro a b ⟨x, hx⟩
    exact ⟨x * b.val, by rw [D.leibniz, b.property, mul_zero, add_zero, hx]; rfl⟩

/-- The actual quotient of closed elements by exact elements. -/
abbrev CohomologyRing := D.cycles ⧸ D.boundaries

/-- The class map, with its proved multiplicativity. -/
def classMap : D.cycles →ₐ[R] D.CohomologyRing := Ideal.Quotient.mkₐ R D.boundaries

@[simp] theorem classMap_boundary (a : A) : D.classMap (D.boundary a) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).mpr ⟨a, rfl⟩

theorem classMap_eq_iff (a b : D.cycles) :
    D.classMap a = D.classMap b ↔ ∃ x : A, D.d x = a.val - b.val :=
  Ideal.Quotient.eq

/-- The cup product is represented by the product of closed representatives. -/
theorem classMap_mul (a b : D.cycles) :
    D.classMap (a * b) = D.classMap a * D.classMap b := map_mul D.classMap a b

/-- Both representatives may be changed by arbitrary boundaries. -/
theorem product_independent (a a' b b' : D.cycles)
    (ha : ∃ x : A, D.d x = a.val - a'.val)
    (hb : ∃ y : A, D.d y = b.val - b'.val) :
    D.classMap (a * b) = D.classMap (a' * b') := by
  rw [D.classMap_mul, D.classMap_mul, (D.classMap_eq_iff a a').mpr ha,
    (D.classMap_eq_iff b b').mpr hb]

theorem classMap_surjective : Function.Surjective D.classMap :=
  Ideal.Quotient.mkₐ_surjective R D.boundaries

end ParityDifferential
end WP.Geometry.Cohomology
