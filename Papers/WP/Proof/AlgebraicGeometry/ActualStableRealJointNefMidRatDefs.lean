import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropGenus

/-! Rational majorants after cancellation of the common power of π² / 2. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

def k (r n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * oddFactorial r / ((n.factorial : ℚ) * oddFactorial (r + n))

def p : ℕ → ℚ
  | n => k 2 n - ∑ i : Fin n, p i.val * k 1 (n - i.val)
termination_by n => n
decreasing_by exact i.isLt

def t (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => 1 / 5 * x / ((n : ℚ) + 1) *
      ∑ i : Fin (n + 1), t x i.val * p (n - i.val)
termination_by n => n
decreasing_by exact i.isLt

theorem k_eq (r n : ℕ) :
    k r n = (-1 : ℚ) ^ n * oddFactorial r / ((n.factorial : ℚ) * oddFactorial (r + n)) := rfl

theorem p_eq (n : ℕ) : p n = k 2 n - ∑ i : Fin n, p i.val * k 1 (n - i.val) := by
  rw [p]

theorem t_zero (x : ℚ) : t x 0 = 1 := by rw [t]

theorem t_succ (x : ℚ) (n : ℕ) :
    t x (n + 1) = 1 / 5 * x / ((n : ℚ) + 1) *
      ∑ i : Fin (n + 1), t x i.val * p (n - i.val) := by
  rw [t]

def u (g : ℕ) : ℚ := (oddFactorial (3 * g - 2) : ℚ) / (24 ^ g * g.factorial)

def b (h i : ℕ) : ℚ :=
  if i ≤ 3 * h then
    (6 * (h : ℚ) - 1) * u h * (1 - ((3 * h - i : ℕ) : ℚ) / (3 * (h : ℚ) - 1 / 2)) *
      t (if h = 1 then 5 / 9 else 2 * h - 77 / 100) (3 * h - i)
  else 0

def w (h i : ℕ) : ℚ :=
  if i ≤ 3 * h - 2 then
    u h * (1 - ((3 * h - 2 - i : ℕ) : ℚ) / (3 * (h : ℚ) - 87 / 40)) *
      t (2 * h - 29 / 20) (3 * h - 2 - i)
  else 0

def lo (g m : ℕ) : ℚ :=
  u g * ((1 - (m : ℚ) / (3 * g - 147 / 40)) * t (2 * g - 49 / 20) m)

def bm (g N : ℕ) : ℚ :=
  ∑ h ∈ Finset.Icc 1 (g - 1), ∑ i ∈ Finset.Icc 2 (N - 2),
    ((min (i - 1) (N - i - 1) : ℕ) : ℚ) * b h i * b (g - h) (N - i + 1)

def wm (g N : ℕ) : ℚ :=
  ∑ h ∈ Finset.Icc 2 (g - 1), ∑ i ∈ Finset.Icc 2 (N - 2),
    ((min (i - 1) (N - i - 1) : ℕ) : ℚ) * w h i * w (g + 1 - h) (N - i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
