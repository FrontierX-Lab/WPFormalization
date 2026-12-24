import Mathlib
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.JacobiComparison
/-! Relative error in the radial derivative of angular energy and a scalar Taylor bound. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh
open WP.V5.Geometry.ConformalNormal.MetricConstruction
private theorem scalar_error {T C : ℝ}
    {f g : ℝ → ℝ} (hD : ∀ x ∈ Icc 0 T, HasDerivAt f (g x) x)
    (hBound : ∀ x ∈ Icc 0 T, |g x| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t - f 0| ≤ C * t := by
  rcases ht.1.eq_or_lt with hZero | hPos
  · simp [← hZero]
  have hSub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hCont : ContinuousOn f (Icc 0 t) :=
    fun x hx ↦ (hD x (hSub hx)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hEq⟩ := exists_hasDerivAt_eq_slope f g hPos hCont
    (fun x hx ↦ hD x (hSub ⟨hx.1.le, hx.2.le⟩))
  rw [sub_zero, eq_div_iff hPos.ne'] at hEq
  rw [← hEq, abs_mul, abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (hBound a (hSub ⟨ha.1.le, ha.2.le⟩)) ht.1

theorem jacobi_relative {t K ε : ℝ} (ht : 0 < t) (hK : 0 < K) (he : 0 < ε)
    (he' : ε ≤ 1) (hs : K * t ^ 2 ≤ ε / 32) {b b' κ : ℝ → ℝ}
    (hB : ∀ s ∈ Icc 0 t, HasDerivAt b (b' s) s ∧ HasDerivAt b' (-κ s * b s) s)
    (hκ : ∀ s ∈ Icc 0 t, |κ s| ≤ K) (h₀ : b 0 = 0) (h₁ : b' 0 = 1) :
    0 ≤ b t ∧ |t * b' t - b t| ≤ ε / 2 * b t := by
  have hb (s : ℝ) (hs' : s ∈ Icc 0 t) :=
    (scalar_jacobi_smallInterval ht.le hK.le (by linarith)
      (fun r hr => (hB r hr).1) (fun r hr => (hB r hr).2) hκ h₀ h₁ hs').2
  have hbt := (hb t ⟨ht.le, le_rfl⟩).1
  have hd (s : ℝ) (hs' : s ∈ Icc 0 t) : HasDerivAt (fun u => u * b' u - b u)
      (s * (-κ s * b s)) s := by
    convert (((hasDerivAt_id' s).mul (hB s hs').2).sub (hB s hs').1) using 1
    ring
  have hu (s : ℝ) (hs' : s ∈ Icc 0 t) : |s * (-κ s * b s)| ≤ t * (K * (3 / 2 * t)) := by
    have hm := hb s hs'
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs'.1,
      abs_of_nonneg (show 0 ≤ b s by linarith [hs'.1])]
    exact mul_le_mul hs'.2 (mul_le_mul (hκ s hs') (by linarith [hs'.2])
      (by linarith [hs'.1]) hK.le)
      (mul_nonneg (abs_nonneg _) (by linarith [hs'.1])) ht.le
  have h := scalar_error hd hu (t := t) ⟨ht.le, le_rfl⟩
  rw [zero_mul, h₀, sub_zero, sub_zero] at h
  refine ⟨by linarith, h.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hs ht.le, mul_le_mul_of_nonneg_left hbt he.le,
    mul_pos he ht]

theorem radial_error {t b u C D ε : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (hb : 0 ≤ b) (ht : |t * u - b| ≤ ε / 2 * b) :
    |(2 * C + 2 * b * (u * t) * D) - 2 * (C + b ^ 2 * D)| ≤ ε * (C + b ^ 2 * D) := by
  rw [show (2 * C + 2 * b * (u * t) * D) - 2 * (C + b ^ 2 * D) =
    (2 * b * D) * (t * u - b) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * b * D by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by linarith [mul_nonneg he hc])

theorem quadratic_error {f : ℝ → ℝ} {m ε : ℝ} (hm : 0 ≤ m) (he : 0 ≤ ε)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
      |deriv (deriv f) s - 2 * m| ≤ ε * m) :
    |f 1 - f 0 - deriv f 0 - m| ≤ ε * m := by
  have h₁ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => deriv f r - 2 * m * r) (deriv (deriv f) s - 2 * m) s := by
    simpa using! (hf s hs).2.1.hasDerivAt.sub ((hasDerivAt_id' s).const_mul (2 * m))
  have h₂ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => f r - deriv f 0 * r - m * r ^ 2)
        (deriv f s - 2 * m * s - deriv f 0) s := by
    convert ((hf s hs).1.hasDerivAt.sub ((hasDerivAt_id' s).const_mul (deriv f 0))).sub
      (((hasDerivAt_id' s).pow 2).const_mul m) using 1
    ring
  have h₃ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |deriv f s - 2 * m * s - deriv f 0| ≤ ε * m := by
    have h := scalar_error h₁ (fun t ht => (hf t ht).2.2) hs
    rw [mul_zero, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg he hm) hs.2)
  have h := scalar_error h₂ h₃ (t := 1) ⟨zero_le_one, le_rfl⟩
  simpa only [one_pow, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    show f 1 - deriv f 0 - m - f 0 = f 1 - f 0 - deriv f 0 - m by ring] using h

end WP.V5.Spectral.PlanarCutoffs.Mesh
