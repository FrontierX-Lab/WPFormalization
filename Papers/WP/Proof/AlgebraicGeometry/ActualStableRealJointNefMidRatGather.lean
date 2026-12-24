import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatSpec

/-! Transport shifted finite sums and collect powers of the common denominator. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem sn_icc {f : ℕ → ℕ} {F : ℕ → ℚ} {n a b : ℕ} (ha : 0 < a)
    (he : a + n = b + 1) (hf : ∀ j, j < n → (f j : ℚ) = F (j + a)) :
    (sn f n : ℚ) = ∑ i ∈ Finset.Icc a b, F i := by
  induction n generalizing b with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega : b < a), Finset.sum_empty, sn, Nat.cast_zero]
  | succ n ih =>
    obtain ⟨c,rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [sn, Nat.cast_add, Finset.sum_Icc_succ_top (by omega),
      ih (b := c) (by omega) (fun j hj => hf j (by omega)),
      hf n (by omega), show n + a = c + 1 by omega]

theorem gather {c i j m : ℕ} {a b z : ℚ} {x y : ℕ}
    (hx : (x : ℚ) = z * (D : ℚ) ^ i * a) (hy : (y : ℚ) = z * (D : ℚ) ^ j * b)
    (he : x = 0 ∧ a = 0 ∨ y = 0 ∧ b = 0 ∨ i + j = m) :
    ((c * x * y : ℕ) : ℚ) = z ^ 2 * (D : ℚ) ^ m * ((c : ℚ) * a * b) := by
  rcases he with ⟨h,h'⟩|⟨h,h'⟩|h
  · simp [h,h']
  · simp [h,h']
  rw [Nat.cast_mul, Nat.cast_mul, hx, hy, ← h, pow_add]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
