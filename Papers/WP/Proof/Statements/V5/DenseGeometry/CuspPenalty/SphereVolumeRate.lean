import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereCoefficientRate
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereFactorRate

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry
open Set Filter WP.Analysis SphereVolume
open scoped Topology

/-- The exact original HT sphere volume whole head, with its physical scale,
N! and (N+1)^(-7/2). The unique deferred input is generic FS relative transfer. -/
theorem htsphere_volume_proved (P : PsiTheory) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      |volumeModel P 0 N /
          (physicalP ^ (N - 3) * (N.factorial : ℝ) *
            Real.rpow ((N : ℝ) + 1) (-7 / 2 : ℝ) * xCritical ^ (-(N : ℤ))) - B|
        ≤ C / (N : ℝ) := by
  obtain ⟨A, hA, I, hI, hcoef⟩ := planar_coefficient_relative_rate P
  obtain ⟨K, hK, J, hfactor⟩ := sphere_shift_factor_relative_rate
  let D : ℝ := Real.pi ^ 2 * WP.V5.Brownian.coefficientConstant
  let B : ℝ := D * xCritical ^ 2
  have hD : 0 < D := mul_pos (by positivity)
    WP.V5.Brownian.BC.CoefficientRoot.coefficientConstant_positive
  have hB : 0 < B := mul_pos hD (sq_pos_of_pos xCritical_pos_parameter)
  have hE : 0 < A * K + A + K := by positivity
  refine ⟨B, 3 * B * (A * K + A + K), hB, by positivity, I + J + 3, ?_⟩
  intro N hN hN3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN3
  simp only [Nat.add_comm 3] at hN ⊢
  have hi : I ≤ j + 1 := by omega
  have hj : J ≤ j := by omega
  let m : ℝ := (j : ℝ) + 1
  have hm : 1 ≤ m := by dsimp [m]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hmp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let u : ℝ := realCoeff (PositiveConvolution.planarInverse P) (j + 1) *
    xCritical ^ (j + 1) / (D * Real.rpow m (-3 / 2 : ℝ))
  let t : ℝ := Real.rpow ((m + 3) / m) (7 / 2 : ℝ) /
    (((m + 1) / m) * ((m + 2) / m))
  have hu : |u - 1| ≤ A / m := by
    simpa only [u, D, m, Nat.cast_add, Nat.cast_one] using hcoef (j + 1) hi
  have ht : |t - 1| ≤ K / m := hfactor j hj
  have hprod : (A / m) * (K / m) ≤ (A * K) / m := by
    calc
      _ = ((A * K) / m) / m := by ring
      _ ≤ _ := div_le_self (by positivity) hm
  have hut : |u * t - 1| ≤ (A * K + A + K) / m := by
    calc
      _ = |(u - 1) * (t - 1) + (u - 1) + (t - 1)| := by congr 1; ring
      _ ≤ |(u - 1) * (t - 1)| + |u - 1| + |t - 1| :=
        (abs_add_le _ _).trans (by linarith [abs_add_le ((u - 1) * (t - 1)) (u - 1)])
      _ = |u - 1| * |t - 1| + |u - 1| + |t - 1| := by rw [abs_mul]
      _ ≤ (A / m) * (K / m) + A / m + K / m :=
        add_le_add (add_le_add (mul_le_mul hu ht (abs_nonneg _) (by positivity)) hu) ht
      _ ≤ (A * K + A + K) / m := by rw [add_div, add_div]; linarith
  have hr : Real.rpow m (-3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmp _).ne'
  have he : volumeModel P 0 (j + 3) / sphereLeadingScale (j + 3) = B * (u * t) := by
    rw [planar_volume_ratio_identity]
    dsimp only [B, u, t, m]
    simp only [Real.rpow_eq_pow] at hr ⊢
    field_simp [hD.ne', hr]
  change |volumeModel P 0 (j + 3) / sphereLeadingScale (j + 3) - B| ≤ _
  rw [he, show B * (u * t) - B = B * (u * t - 1) by ring,
    abs_mul, abs_of_pos hB]
  have hNpos : 0 < (j + 3 : ℕ) := by omega
  have hNreal : 0 < ((j + 3 : ℕ) : ℝ) := by exact_mod_cast hNpos
  have hnm : ((j + 3 : ℕ) : ℝ) ≤ 3 * m := by dsimp [m]; push_cast; nlinarith
  calc
    _ ≤ B * ((A * K + A + K) / m) := mul_le_mul_of_nonneg_left hut hB.le
    _ ≤ 3 * B * (A * K + A + K) / ((j + 3 : ℕ) : ℝ) := by
      apply (le_div_iff₀ hNreal).mpr
      rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
      apply (div_le_iff₀ hmp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hnm (mul_nonneg hB.le hE.le)]

end WP.V5.DenseGeometry
