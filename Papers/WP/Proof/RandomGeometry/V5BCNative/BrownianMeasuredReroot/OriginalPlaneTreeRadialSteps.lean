import Mathlib

/-! A radial segment adjacent to an interior point pays for an edge of the
mesh. The two endpoints cannot both pay for the same edge, since their labels
would have to decrease in both directions. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

variable {X : Type*} [PseudoMetricSpace X]

/-- An interior vertex has a certified segment to one of its two neighbours,
with the label decreasing away from the vertex. -/
def Radial (x : ℕ → X) (z : ℕ → ℝ) (h : ℝ) (i : ℕ) : Prop :=
  (z i < z (i + 1) ∧ dist (x i) (x (i + 1)) ≤ h) ∨
  (z (i + 2) < z (i + 1) ∧ dist (x (i + 1)) (x (i + 2)) ≤ h)

theorem dist_le_radial_mesh (x : ℕ → X) (z b : ℕ → ℝ) {n : ℕ} {h B : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hl : ∀ i ≤ n, dist (x i) (x (i + 1)) ≤ B)
    (hb : ∀ i < n, 0 ≤ b i)
    (he : ∀ i < n, Radial x z h i ∨ 1 ≤ b i) :
    dist (x 0) (x (n + 1)) ≤ ((n : ℝ) + 1) * h + (1 + ∑ i ∈ Finset.range n, b i) * B := by
  classical
  let good (i : ℕ) := z i < z (i + 1) ∧ dist (x i) (x (i + 1)) ≤ h
  let pay (i : ℕ) : ℝ := if good i then B else 0
  have hpay (i : ℕ) : 0 ≤ pay i := by
    unfold pay
    split <;> positivity
  have hstart (i : ℕ) (hi : i ≤ n) :
      dist (x i) (x (i + 1)) + pay i ≤ h + B := by
    unfold pay
    split
    · next H => exact add_le_add_left H.2 _
    · linarith only [hh, hl i hi]
  have hnext (i : ℕ) (hi : i < n) :
      dist (x (i + 1)) (x (i + 2)) + pay (i + 1) ≤ h + pay i + b i * B := by
    have hp := mul_nonneg (hb i hi) hB
    rcases he i hi with (h₁ | h₂) | h₃
    · have hEq : pay i = B := ite_eq_left h₁
      rw [hEq]
      exact (hstart _ hi).trans (le_add_of_nonneg_right hp)
    · have hEq : pay (i + 1) = 0 := ite_eq_right (fun hg => lt_asymm h₂.1 hg.1)
      rw [hEq]
      linarith only [h₂.2, hp, hpay i]
    · linarith only [hstart (i + 1) hi, hpay i, mul_le_mul_of_nonneg_right h₃ hB]
  have hsum (m : ℕ) (hm : m ≤ n) :
      dist (x 0) (x (m + 1)) + pay m ≤
        ((m : ℝ) + 1) * h + (1 + ∑ i ∈ Finset.range m, b i) * B := by
    induction m with
    | zero => simpa using hstart 0 (Nat.zero_le _)
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih (by omega), hnext m hm, dist_triangle (x 0) (x (m + 1)) (x (m + 2))]
  exact (le_add_of_nonneg_right (hpay n)).trans (hsum n le_rfl)

theorem dist_le_of_radial_mesh {s t : X} {D : ℝ} (x : ℕ → ℕ → X)
    (z b : ℕ → ℕ → ℝ) (h B : ℕ → ℝ)
    (h₀ : ∀ n, x n 0 = s) (h₁ : ∀ n, x n (n + 1) = t)
    (hh : ∀ n, 0 ≤ h n) (hB : ∀ n, 0 ≤ B n)
    (hl : ∀ n, ∀ i ≤ n, dist (x n i) (x n (i + 1)) ≤ B n)
    (hb : ∀ n, ∀ i < n, 0 ≤ b n i)
    (he : ∀ n, ∀ i < n, Radial (x n) (z n) (h n) i ∨ 1 ≤ b n i)
    (hLen : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * h n) atTop (𝓝 D))
    (hBad : Tendsto (fun n => (1 + ∑ i ∈ Finset.range n, b n i) * B n) atTop (𝓝 0)) :
    dist s t ≤ D := by
  have ht := hLen.add hBad
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards with n
  simpa only [h₀, h₁] using dist_le_radial_mesh (x n) (z n) (b n) (hh n) (hB n)
    (hl n) (hb n) (he n)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
