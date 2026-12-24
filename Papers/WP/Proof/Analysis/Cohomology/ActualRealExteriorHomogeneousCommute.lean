import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! The graded sign rule for arbitrary real homogeneous exterior elements,
extending the signed commutation law for generators. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Actual exterior elements of degrees `p` and `q` commute with sign `(-1)^(q*p)`. -/
theorem actualRealExterior_homogeneous_commute {p q : ℕ} (a : ⋀[ℝ]^p V) (b : ⋀[ℝ]^q V) :
    (a : ExteriorAlgebra ℝ V) * ↑b = ((-1 : ℤˣ) ^ (q * p)) • (↑b * (a : ExteriorAlgebra ℝ V)) := by
  have ha : (a : ExteriorAlgebra ℝ V) ∈
      Submodule.span ℝ (Set.range (ExteriorAlgebra.ιMulti ℝ p)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
    exact a.property
  have hb : (b : ExteriorAlgebra ℝ V) ∈
      Submodule.span ℝ (Set.range (ExteriorAlgebra.ιMulti ℝ q)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
    exact b.property
  refine Submodule.span_induction (p := fun x _ => x * (b : ExteriorAlgebra ℝ V) =
    ((-1 : ℤˣ) ^ (q * p)) • ((b : ExteriorAlgebra ℝ V) * x)) ?_ ?_ ?_ ?_ ha
  · intro x hx
    obtain ⟨u, rfl⟩ := hx
    refine Submodule.span_induction (p := fun y _ => ExteriorAlgebra.ιMulti ℝ p u * y =
      ((-1 : ℤˣ) ^ (q * p)) • (y * ExteriorAlgebra.ιMulti ℝ p u)) ?_ ?_ ?_ ?_ hb
    · rintro y ⟨v, rfl⟩
      exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℝ u v
    · simp
    · intro x y _ _ hx hy
      simp only [mul_add, add_mul, smul_add, hx, hy]
    · intro c x _ hx
      rw [mul_smul_comm, smul_mul_assoc, hx, smul_comm c]
  · simp
  · intro x y _ _ hx hy
    simp only [add_mul, mul_add, smul_add, hx, hy]
  · intro c x _ hx
    rw [smul_mul_assoc, mul_smul_comm, hx, smul_comm c]

end WP.Geometry.Cohomology
