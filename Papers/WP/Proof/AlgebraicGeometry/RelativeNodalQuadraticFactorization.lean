import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The algebraic change of two coordinates used after a splitting root of the nodal quadratic. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R]

/-- A unit root of the coefficient quadratic gives two actual linear factors of the original binary quadratic. -/
theorem nodalQuadratic_factor_of_unit_root (a b c u v : R) (t : Rˣ)
    (ht : (t : R) ^ 2 - b * t + a * c = 0) :
    (u + (↑t⁻¹ : R) * c * v) * (a * u + (t : R) * v) = a * u ^ 2 + b * u * v + c * v ^ 2 := by
  have hroot : (t : R) ^ 2 + a * c = b * t := by linear_combination ht
  have hunit : (t : R) * (↑t⁻¹ : R) = 1 := Units.mul_inv t
  have hb : (t : R) + a * c * (↑t⁻¹ : R) = b := by
    calc
      (t : R) + a * c * (↑t⁻¹ : R) = (t : R) * ((t : R) * (↑t⁻¹ : R)) + a * c * (↑t⁻¹ : R) := by rw [hunit, mul_one]
      _ = ((t : R) ^ 2 + a * c) * (↑t⁻¹ : R) := by ring
      _ = b := by rw [hroot, mul_assoc, hunit, mul_one]
  calc
    _ = a * u ^ 2 + ((t : R) + a * c * (↑t⁻¹ : R)) * u * v + ((t : R) * (↑t⁻¹ : R)) * c * v ^ 2 := by
      ring
    _ = _ := by rw [hb, hunit, one_mul]

/-- When both diagonal coefficients vanish at the chosen point, the two new coordinates have the required original linear parts there. -/
theorem nodalQuadratic_factor_linear_parts (P I : Ideal R) (a b c u v : R) (t : Rˣ)
    (ha : a ∈ P) (hc : c ∈ P) (ht : (t : R) - b ∈ P) (hu : u ∈ I) (hv : v ∈ I) :
    (u + (↑t⁻¹ : R) * c * v) - u ∈ P * I ∧ (a * u + (t : R) * v) - b * v ∈ P * I := by
  constructor
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_mul (P.mul_mem_left _ hc) hv
  · rw [show a * u + (t : R) * v - b * v = a * u + ((t : R) - b) * v by ring]
    exact (P * I).add_mem (Ideal.mul_mem_mul ha hu) (Ideal.mul_mem_mul ht hv)

end WP.AlgebraicGeometry
