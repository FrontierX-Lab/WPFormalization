import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLowerTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- Local comparison polynomial, in distance from the middle and from the top. -/
def windowPolynomial (i r : ℝ) :=
  let t := i + r
  let A := (i + 2) * (2 * t + 7)
  let B := 2 * r + 1
  (B + 4) * ((25 * t - 12) * (2 * t + 7) - 5 * B * (B + 4) - 5 * B ^ 2) - 20 * A * B

theorem windowPolynomial_nonneg (i r : ℕ) (h : 6 ≤ 2 * i + r) :
    0 ≤ windowPolynomial i r := by
  rcases i with _|_|_|i
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ r by omega)
    simp only [windowPolynomial, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
    positivity
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ r by omega)
    simp only [windowPolynomial, Nat.cast_succ, Nat.cast_zero, Nat.cast_add]
    ring_nf
    positivity
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
    simp only [windowPolynomial, Nat.cast_succ, Nat.cast_zero, Nat.cast_add]
    ring_nf
    positivity
  simp only [windowPolynomial, Nat.cast_succ]
  ring_nf
  positivity


def windowThreshold (A B : ℝ) := (B + 4) * B * (B + 2) / 2 + A * B

theorem window_threshold_le (m t : ℕ) (hm : 1 ≤ m) (ht : m ≤ t + 1) (hd : 7 ≤ m + t) :
    let A := ((m : ℝ) + 1) * (2 * t + 7)
    let B := 2 * (t : ℝ) + 3 - 2 * m
    windowThreshold A B ≤
      (B + 4) * ((13 / 20 * (t : ℝ) + 3 / 5 * (t - 1 : ℝ)) * (2 * t + 7)) := by
  let i := m - 1
  let r := t + 1 - m
  have he : m = i + 1 := by unfold i; omega
  have he' : t = i + r := by unfold i r; omega
  have h := windowPolynomial_nonneg i r (by omega)
  simp only [he, he', windowThreshold, Nat.cast_add, Nat.cast_one]
  unfold windowPolynomial at h
  linear_combination h / 20

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
