import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! The signed coordinate Leibniz identity in the actual exterior algebra.
The result is the algebraic step needed after differentiating forms in local coordinates. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.Geometry.Cohomology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A covector anticommutes with every element of the actual homogeneous exterior power,
with the parity sign of that degree. -/
theorem actualCovector_mul_homogeneous {p : ℕ} (ℓ : V) (a : ⋀[ℝ]^p V) :
    ExteriorAlgebra.ι ℝ ℓ * (a : ExteriorAlgebra ℝ V) =
      ((-1 : ℤˣ) ^ p) • ((a : ExteriorAlgebra ℝ V) * ExteriorAlgebra.ι ℝ ℓ) := by
  have ha : (a : ExteriorAlgebra ℝ V) ∈
      Submodule.span ℝ (Set.range (ExteriorAlgebra.ιMulti ℝ p)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
    exact a.property
  refine Submodule.span_induction (p := fun z _ => ExteriorAlgebra.ι ℝ ℓ * z =
    ((-1 : ℤˣ) ^ p) • (z * ExteriorAlgebra.ι ℝ ℓ)) ?_ ?_ ?_ ?_ ha
  · intro z hz
    obtain ⟨v, rfl⟩ := hz
    exact ExteriorAlgebra.ι_mul_ιMulti_anticomm ℝ ℓ v
  · simp
  · intro x y _ _ hx hy
    simp only [mul_add, add_mul, smul_add, hx, hy]
  · intro c x _ hx
    rw [mul_smul_comm, smul_mul_assoc, hx, smul_comm c]

set_option maxHeartbeats 500000 in
-- Keep the original signed exterior products in each genuine coordinate term.
/-- The sum arising from the real coordinate derivative of a wedge is exactly the
Leibniz sum in the original graded exterior algebra. -/
theorem actualExteriorCoordinate_leibniz {I : Type} [Fintype I] {p : ℕ}
    (e : I → V) (a : ⋀[ℝ]^p V) (b : ExteriorAlgebra ℝ V)
    (Da Db : I → ExteriorAlgebra ℝ V) :
    (∑ i, ExteriorAlgebra.ι ℝ (e i) * (Da i * b + (a : ExteriorAlgebra ℝ V) * Db i)) =
      (∑ i, ExteriorAlgebra.ι ℝ (e i) * Da i) * b +
        ((-1 : ℤˣ) ^ p) • ((a : ExteriorAlgebra ℝ V) * ∑ i, ExteriorAlgebra.ι ℝ (e i) * Db i) := by
  have hLeft : (∑ i, ExteriorAlgebra.ι ℝ (e i) * (Da i * b)) =
      (∑ i, ExteriorAlgebra.ι ℝ (e i) * Da i) * b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact (mul_assoc _ _ _).symm
  have hRight : (∑ i, ExteriorAlgebra.ι ℝ (e i) * ((a : ExteriorAlgebra ℝ V) * Db i)) =
      ((-1 : ℤˣ) ^ p) • ((a : ExteriorAlgebra ℝ V) * ∑ i, ExteriorAlgebra.ι ℝ (e i) * Db i) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, actualCovector_mul_homogeneous (e i) a, smul_mul_assoc, mul_assoc]
  simp only [mul_add, Finset.sum_add_distrib, hLeft, hRight]

end WP.Geometry.Cohomology
