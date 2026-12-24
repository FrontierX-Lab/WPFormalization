import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossModel

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def CrossRow (T : ℝ → ℕ → ℝ) (p A r : ℝ) (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i, 2 ≤ i → 0 ≤ f i ∧ (f i ≠ 0 → i ≤ d ∧ ((d - i : ℕ) : ℝ) ≤ A ∧
    f i ≤ r * (1 - ((d - i : ℕ) : ℝ) / A) * T p (d - i))

def CrossWeight (N : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 2 (N - 2), 0 ≤ w i ∧ w i ≤ (i : ℝ) - 1 ∧ w i ≤ ((N - i : ℕ) : ℝ) - 1

def crossDiag (N : ℕ) (w f u : ℕ → ℝ) :=
  ∑ i ∈ Finset.Icc 2 (N - 2), w i * f i * u (N - i)

theorem CrossRow.next {T : ℝ → ℕ → ℝ} {p A r : ℝ} {d : ℕ} {f : ℕ → ℝ}
    (h : CrossRow T p A r d f) :
    CrossRow T p A r (d - 1) (fun i => f (i + 1)) := by
  intro i hi
  obtain ⟨hf, hf'⟩ := h (i + 1) (by omega)
  refine ⟨hf, fun he => ?_⟩
  obtain ⟨hl, hh⟩ := hf' he
  rw [show d - 1 - i = d - (i + 1) by omega]
  exact ⟨by omega, hh⟩

theorem cross_mirror {N : ℕ} {w : ℕ → ℝ} (hw : CrossWeight N w) (f u : ℕ → ℝ) :
    CrossWeight N (fun i => w (N - i)) ∧
      crossDiag N w f u = crossDiag N (fun i => w (N - i)) u f := by
  have hi (i : ℕ) (hi : i ∈ Finset.Icc 2 (N - 2)) : N - i ∈ Finset.Icc 2 (N - 2) := by
    simp only [Finset.mem_Icc] at *
    omega
  have he (i : ℕ) (hi : i ∈ Finset.Icc 2 (N - 2)) : N - (N - i) = i := by
    rw [Finset.mem_Icc] at hi
    omega
  constructor
  · intro i h
    obtain ⟨h₀, h₁, h₂⟩ := hw _ (hi _ h)
    rw [he i h] at h₂
    exact ⟨h₀, h₂, h₁⟩
  refine Finset.sum_nbij' (fun i => N - i) (fun i => N - i) hi hi he he fun i hi' => ?_
  simp only [he i hi']
  ring

theorem cross_diag_estimate {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {p q R : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ R)
    {d m N : ℕ} {w f u : ℕ → ℝ}
    (h : ∀ i ∈ Finset.Icc 2 (N - 2), f i ≠ 0 → u (N - i) ≠ 0 →
      i ≤ d ∧ d - i ≤ m ∧ w i * f i * u (N - i) ≤ R * (T p (d - i) * T q (m - (d - i)))) :
    crossDiag N w f u ≤ R * T (p + q) m := by
  classical
  let S := (Finset.Icc 2 (N - 2)).filter fun i => f i ≠ 0 ∧ u (N - i) ≠ 0
  have he : crossDiag N w f u = ∑ i ∈ S, w i * f i * u (N - i) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hn
    simp only [Finset.mem_filter, hi, true_and] at hn
    by_cases hf : f i = 0
    · rw [hf, mul_zero, zero_mul]
    rw [not_ne_iff.mp (fun hu => hn ⟨hf, hu⟩), mul_zero]
  have hs (i) (hi : i ∈ S) :=
    h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  rw [he, ← L.conv p q m hp hq, Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun i => d - i) ?_ ?_ (fun i hi => (hs i hi).2.2)
    fun i _ _ => mul_nonneg hr (mul_nonneg (L.nonneg hp i) (L.nonneg hq _))
  · intro i hi j hj hij
    have hi' := (hs i hi).1
    have hj' := (hs j hj).1
    dsimp only at hij
    omega
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi).2.1)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
