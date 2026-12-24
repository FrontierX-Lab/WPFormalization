import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatExpand

/-! Scale the two row majorants and their common lower bound by integer factors. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem u_scaled (h : ℕ) (hh : 1 ≤ h) (ht : h ≤ 23) : u h * (H : ℚ) = (uh h : ℚ) := by
  have he := congrArg (Nat.cast : ℕ → ℚ) (uh_eq h hh ht)
  push_cast at he
  have hf : (h.factorial : ℚ) ≠ 0 := by exact_mod_cast h.factorial_ne_zero
  rw [u, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by positivity) hf), mul_comm]
  exact he.symm

private theorem scale_transfer (x n q s z : ℕ) (a v : ℚ)
    (hc : good x n) (hn : n ≤ 64) (hm : q * n ≤ s)
    (he : v * (H : ℚ) = (z : ℚ) * s) (hs : (s : ℚ) = (q : ℚ) * a) (ha : 0 < a) :
    v * (1 - (n : ℚ) / a) * t ((x : ℚ) / 900) n =
      ((z * (s - q * n) * tn x n : ℕ) : ℚ) / ((H : ℚ) * (D : ℚ) ^ n) := by
  have hH : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by decide)
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide)
  rw [eq_div_iff (mul_ne_zero hH (pow_ne_zero n hD)), mul_mul_mul_comm, t_scaled x n hc hn,
    Nat.cast_mul, Nat.cast_mul z, Nat.cast_sub hm, Nat.cast_mul q,
    mul_right_comm v, he, hs]
  congr 1
  field_simp

theorem b_scaled (h i : ℕ) (hh : 1 ≤ h) (ht : h ≤ 22) (hi : 2 ≤ i)
    (hc : good (bx h) (3 * h - 2)) :
    b h i = (bn h i : ℚ) / ((H : ℚ) * (D : ℚ) ^ (3 * h - i)) := by
  by_cases hd : i ≤ 3 * h
  · have hx : (if h = 1 then 5 / 9 else 2 * h - 77 / 100 : ℚ) = (bx h : ℚ) / 900 := by
      unfold bx
      split
      · norm_num
      rw [Nat.cast_sub (by omega : 693 ≤ 1800 * h)]
      push_cast
      ring
    rw [b, bn, ite_eq_left hd, ite_eq_left hd, hx]
    refine scale_transfer _ _ _ _ _ _ _ (hc.mono (by omega)) (by omega) (by omega) ?_ ?_ ?_
    · rw [mul_assoc, u_scaled h hh (by omega), Nat.cast_sub (by omega : 1 ≤ 6 * h)]
      push_cast
      ring
    · rw [Nat.cast_sub (by omega : 1 ≤ 6 * h)]
      push_cast
      ring
    linarith [show (1 : ℚ) ≤ h by exact_mod_cast hh]
  rw [b, bn, ite_eq_right hd, ite_eq_right hd, Nat.cast_zero, zero_div]

theorem w_scaled (h i : ℕ) (hh : 2 ≤ h) (ht : h ≤ 22) (hi : 2 ≤ i)
    (hc : good (wx h) (3 * h - 4)) :
    w h i = (wn h i : ℚ) / ((H : ℚ) * (D : ℚ) ^ (3 * h - 2 - i)) := by
  by_cases hd : i ≤ 3 * h - 2
  · have hx : 2 * (h : ℚ) - 29 / 20 = (wx h : ℚ) / 900 := by
      have he : (wx h : ℚ) + 1305 = 1800 * h := by
        exact_mod_cast (show wx h + 1305 = 1800 * h by unfold wx; omega)
      linarith only [he]
    rw [w, wn, ite_eq_left hd, ite_eq_left hd, hx]
    refine scale_transfer _ _ _ _ _ _ _ (hc.mono (by omega)) (by omega) (by omega) ?_ ?_ ?_
    · rw [u_scaled h (by omega) (by omega), ← Nat.cast_mul, wh_eq h hh ht]
    · rw [Nat.cast_sub (by omega : 87 ≤ 120 * h)]
      push_cast
      ring
    linarith [show (2 : ℚ) ≤ h by exact_mod_cast hh]
  rw [w, wn, ite_eq_right hd, ite_eq_right hd, Nat.cast_zero, zero_div]

theorem lo_scaled (g m : ℕ) (hg : 11 ≤ g) (ht : g < 24) (hm : m ≤ 3 * g - 5)
    (hc : good (lx g) (3 * g - 5)) :
    lo g m = (lon g m : ℚ) / ((H : ℚ) * (D : ℚ) ^ m) := by
  have hx : 2 * (g : ℚ) - 49 / 20 = (lx g : ℚ) / 900 := by
    have he : (lx g : ℚ) + 2205 = 1800 * g := by
      exact_mod_cast (show lx g + 2205 = 1800 * g by unfold lx; omega)
    linarith only [he]
  rw [lo, lon, hx, ← mul_assoc]
  refine scale_transfer _ _ _ _ _ _ _ (hc.mono hm) (by omega) (by omega) ?_ ?_ ?_
  · rw [u_scaled g (by omega) (by omega), ← Nat.cast_mul, lh_eq g hg ht]
  · rw [Nat.cast_sub (by omega : 147 ≤ 120 * g)]
    push_cast
    ring
  linarith [show (11 : ℚ) ≤ g by exact_mod_cast hg]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
