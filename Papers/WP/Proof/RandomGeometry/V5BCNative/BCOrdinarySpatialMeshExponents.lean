import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact base-32 exponents for the original arity and spatial
interpolation bounds. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The 24th spatial moment uses the twelfth power of the arity
Hölder exponent at the original base-32 grid spacing. -/
theorem ordinarySpatialMesh_spacing_rpow_twelve_fifths (k : ℕ) :
    (((32 : ℝ)^k)⁻¹)^(12/5 : ℝ) = (1/2 : ℝ)^(12*k) := by
  rw [show (32 : ℝ) = 2^5 by norm_num,← pow_mul,← inv_pow,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  have h : ((5*k : ℕ) : ℝ)*(12/5 : ℝ) = ((12*k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h,Real.rpow_natCast,one_div]

/-- A base-32 union at threshold `(7/8)^k` gives exactly the `k`th
power of the spatial geometric rate. -/
theorem ordinarySpatialMesh_union_rate (k : ℕ) :
    (32 : ℝ)^k * ((1/2 : ℝ)^(12*k) / ((7/8 : ℝ)^k)^24) =
      ((32 : ℝ)*((1/2 : ℝ)^12/(7/8 : ℝ)^24))^k := by
  rw [pow_mul (1/2 : ℝ) 12 k,←pow_mul (7/8 : ℝ) k 24,Nat.mul_comm k 24,
    pow_mul (7/8 : ℝ) 24 k,←div_pow,←mul_pow]

/-- The exact geometric factor is strictly below one. -/
theorem ordinarySpatialMesh_union_factor_lt_one :
    (32 : ℝ)*((1/2 : ℝ)^12/(7/8 : ℝ)^24) < 1 := by norm_num

end WP.V5.Brownian.BC.OrdinaryOffspring
