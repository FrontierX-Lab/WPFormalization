import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidBessel

/-! Bounds for the weighted products on a fixed diagonal, including zero entries. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem product_bound {N i r s m : ℕ} {v : ℕ → ℝ} (hv : CrossWeight N v)
    (hi : i ∈ Finset.Icc 2 (N - 2)) {a c : ℝ} {x y : ℚ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : a ≤ (x : ℝ) * ρ ^ r) (hy : c ≤ (y : ℝ) * ρ ^ s)
    (he : x = 0 ∨ y = 0 ∨ r + s = m) :
    v i * a * c ≤ ((((min (i - 1) (N - i - 1) : ℕ) : ℚ) * x * y : ℚ) : ℝ) * ρ ^ m := by
  obtain ⟨h₀,h₁,h₂⟩ := hv i hi
  rw [Finset.mem_Icc] at hi
  have hw : v i ≤ ((min (i - 1) (N - i - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub (by omega : 1 ≤ i),
      Nat.cast_sub (by omega : 1 ≤ N - i), Nat.cast_one]
    exact le_min h₁ h₂
  refine (mul_le_mul (mul_le_mul hw hx ha (h₀.trans hw)) hy hc
    (mul_nonneg (h₀.trans hw) (ha.trans hx))).trans (le_of_eq ?_)
  push_cast
  rcases he with h|h|h
  · simp [h]
  · simp [h]
  rw [← h, pow_add]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
