import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossScalar

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def crossLeft (p A B C : ℝ) :=
  p * (1 - 1 / C) * (1 - (1 - A / (A + B)) / A)

def crossRight (q A B : ℝ) :=
  q * (1 - A / (A + B) / B)

theorem cross_split {A B : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) :
    0 ≤ A / (A + B) ∧ A / (A + B) ≤ 1 ∧
    0 ≤ (1 - A / (A + B)) / A ∧ (1 - A / (A + B)) / A ≤ 1 ∧
    0 ≤ A / (A + B) / B ∧ A / (A + B) / B ≤ 1 := by
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have h₀ : 0 ≤ A / (A + B) := by positivity
  have h₁ : A / (A + B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨h₀, h₁, div_nonneg (sub_nonneg.mpr h₁) hA.le,
    (div_le_one hA).mpr (by linarith), by positivity, (div_le_one hB).mpr (by linarith)⟩

theorem cross_nonneg {A B C p q : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ crossLeft p A B C ∧ 0 ≤ crossRight q A B := by
  obtain ⟨_, _, _, hs, _, ht⟩ := cross_split ha hb
  exact ⟨mul_nonneg (mul_nonneg hp
    (sub_nonneg.mpr ((div_le_one (by linarith : 0 < C)).mpr hc))) (sub_nonneg.mpr hs),
    mul_nonneg hq (sub_nonneg.mpr ht)⟩

theorem cross_loss (p q A B C : ℝ) :
    crossLeft p A B C + crossRight q A B =
      p + q - (p / C + p / A * (1 - 1 / C) * (1 - A / (A + B)) +
        q / B * (A / (A + B))) := by
  unfold crossLeft crossRight
  ring

def crossBP (h : ℕ) : ℝ := if h = 1 then 5 / 9 else 2 * h - 77 / 100

def crossBA (h : ℕ) : ℝ := 3 * h - 1 / 2

def crossWP (h : ℕ) : ℝ := 2 * h - 29 / 20

def crossWA (h : ℕ) : ℝ := 3 * h - 87 / 40

def crossTarget (g : ℕ) : ℝ := 2 * g - 49 / 20

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
