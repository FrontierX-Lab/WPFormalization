import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The surface inequality from restrictions to two curves. For a surface
with divisors X and Y use the twists -iX + jY. Euler characteristics of
the two curve restrictions give first differences in the two directions.
Only the degree-zero ray for X requires a cohomological upper bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

private theorem quadratic_bound (a b c q : ℝ) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, a + b * n + (n : ℝ) * n * q / 2 ≤ c * (n + 1)) : q ≤ 0 := by
  by_contra! hq
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (2 * c - b + |a|)) / q)
  let m := n + 1
  have hm : (1 : ℝ) ≤ m := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx : 2 * (2 * c - b + |a|) < (m : ℝ) * q :=
    (div_lt_iff₀ hq).mp (hn.trans_le (Nat.cast_le.mpr (Nat.le_succ n)))
  have hp := mul_lt_mul_of_pos_left hx (lt_of_lt_of_le zero_lt_one hm)
  have hs := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
  have ht := mul_le_mul_of_nonneg_left hm hc
  linarith only [hp, hs, ht, neg_le_abs a, h m]

/-- The two first differences determine the surface Euler characteristic
on every twist -iX + jY, with no surface Riemann--Roch formula as input. -/
theorem actualSurfaceEuler_of_curve_restrictions
    (χ : ℕ → ℕ → ℝ) (u v a b c : ℝ)
    (hX : ∀ i j : ℕ, χ (i + 1) j = χ i j + u + a * i - b * j)
    (hY : ∀ i j : ℕ, χ i (j + 1) = χ i j + v - b * i + c * j)
    (i j : ℕ) :
    χ i j = χ 0 0 + u * i + v * j + a * i * (i - 1 : ℝ) / 2 -
      b * i * j + c * j * (j - 1 : ℝ) / 2 := by
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hY, ih, Nat.cast_succ]
      ring
  | succ i ih =>
    rw [hX, ih, Nat.cast_succ]
    ring

/-- For intersection numbers a = X², b = X·Y, c = Y², the twists
m(aY - bX) have degree zero on X. A linear bound along just these twists
suffices. The two curve restrictions and the bound may be scaled together. -/
theorem actualSurfaceMixedDegree_from_restrictions
    (χ : ℕ → ℕ → ℝ) (u v K : ℝ) (a b : ℕ) (c : ℝ)
    (ha : 0 < a) (hK : 0 ≤ K)
    (hX : ∀ i j : ℕ, χ (i + 1) j = χ i j + u + (a : ℝ) * i - (b : ℝ) * j)
    (hY : ∀ i j : ℕ, χ i (j + 1) = χ i j + v - (b : ℝ) * i + c * j)
    (hg : ∀ m : ℕ, χ (b * m) (a * m) ≤ K * (m + 1)) :
    (a : ℝ) * c ≤ (b : ℝ) ^ 2 := by
  let d := (u - (a : ℝ) / 2) * b + (v - c / 2) * a
  have hq : (a : ℝ) * ((a : ℝ) * c - (b : ℝ) ^ 2) ≤ 0 := by
    apply quadratic_bound (χ 0 0) d K _ hK
    intro m
    refine le_trans (le_of_eq ?_) (hg m)
    rw [actualSurfaceEuler_of_curve_restrictions χ u v a b c hX hY (b * m) (a * m),
      Nat.cast_mul, Nat.cast_mul]
    dsimp only [d]
    ring
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hq (Nat.cast_pos.mpr ha))

end WP.NefFoundations
