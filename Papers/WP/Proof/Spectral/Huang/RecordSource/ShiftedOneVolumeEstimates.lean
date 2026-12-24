import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolume
import Papers.WP.Proof.HigherOrder.V5SingleWeightRemainderAlgebra

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.HigherOrder WP.V5.Spectral.RetainedProof Finset Real

/-- Normalize a deficit-one physical volume ratio at its literal ambient genus. -/
def normalizedShiftedOneVolume {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n H z ℓ : ℕ) (x : Fin ℓ → ℝ) (g : ℕ) : ℝ :=
  (8 * Real.pi ^ 2) * (g : ℝ) * localShiftedRatio G n H z ℓ x g

def normalizedShiftedOneVolumeSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n H z ℓ : ℕ) (x : Fin ℓ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (localShiftedCoefficient G n H 1 z ℓ x)

/-- The actual deficit-one input in a form suitable for taking a quotient
with a common denominator. Both H=0 and H=1 use the same uniform scale. -/
theorem normalized_shifted_one_volume_estimates {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n H z ℓ q : ℕ) (x : Fin ℓ → ℝ), H ≤ 1 → 1 ≤ z + ℓ →
      z + ℓ + 1 = n + 2 * H → (∀ i, 0 ≤ x i) →
      let A := ((128 * (C * (q + 3)) ^ C : ℕ) : ℝ) * (n + 1 : ℝ)
      let W := (1 + ∑ i, x i) ^ 2
      let E := exp ((∑ i, x i) / 2)
      let S := normalizedShiftedOneVolumeSeries G n H z ℓ x
      (∀ i ≤ q, |PowerSeries.coeff i S| ≤ A ^ i * W ^ i * E) ∧
      ∀ g k : ℕ, 0 < g → A ≤ g → 1 ≤ k → k ≤ q →
        |normalizedShiftedOneVolume G n H z ℓ x g - truncationValue S k (1 / (g : ℝ))| ≤
          A ^ k / (g : ℝ) ^ k * W ^ k * E := by
  obtain ⟨C, hC, hSource⟩ := local_shifted_volume_classical G
  refine ⟨C, hC, ?_⟩
  intro n H z ℓ q x hH hz hdim hx
  let A₀ := ((C * (q + 3) : ℕ) : ℝ) ^ C * (n + 1 : ℝ)
  let A := ((128 * (C * (q + 3)) ^ C : ℕ) : ℝ) * (n + 1 : ℝ)
  let W := (1 + ∑ i, x i) ^ 2
  let E := exp ((∑ i, x i) / 2)
  have hA : A = 128 * A₀ := by dsimp [A, A₀]; push_cast; ring
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hW : 0 ≤ W := sq_nonneg _
  have hEA : 0 ≤ E := (exp_pos _).le
  have hLe (i : ℕ) (hi : i ≤ q) : ((C * (i + H + 1 + 1) : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ A₀ := by
    have hI : i + H + 1 + 1 ≤ q + 3 := by omega
    dsimp [A₀]
    gcongr
  have hAL : A₀ ≤ A := by rw [hA]; linarith
  refine ⟨?_, ?_⟩
  · intro i hi
    have h := (hSource q H 1 n z ℓ x (by decide) hz hdim hx).2 i hi
    rw [normalizedShiftedOneVolumeSeries, PowerSeries.coeff_mk]
    let A' := ((C * (q + H + 1 + 1) : ℕ) : ℝ) ^ C * (n + 1 : ℝ)
    have hEq : A' ^ i * W ^ i * E =
        (n + 1 : ℝ) ^ i * ((C * (q + H + 1 + 1) : ℕ) : ℝ) ^ (C * i) *
          (1 + ∑ l, x l) ^ (2 * i) * E := by dsimp [A', W]; simp only [mul_pow, pow_mul]; ring
    change |localShiftedCoefficient G n H 1 z ℓ x i| ≤ _ at h
    rw [← hEq] at h
    have hA' : 0 ≤ A' := by dsimp [A']; positivity
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hA' ((hLe q le_rfl).trans hAL) _) (pow_nonneg hW _)) hEA)
  · intro g k hg hAg hk hkq
    let J := k - 1
    let A' := ((C * (J + H + 1 + 1) : ℕ) : ℝ) ^ C * (n + 1 : ℝ)
    let D := (8 * Real.pi ^ 2) * (g : ℝ)
    have hD : 0 < D := by dsimp [D]; positivity
    have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
    have hJ : J + 1 = k := by dsimp [J]; omega
    have hAJ : A' ≤ A₀ := hLe J (by dsimp [J]; omega)
    have hdom : A' ≤ (g : ℝ) := hAJ.trans (hAL.trans hAg)
    have hMain := (hSource J H 1 n z ℓ x (by decide) hz hdim hx).1 g hdom
    have hPrefix : truncationValue (normalizedShiftedOneVolumeSeries G n H z ℓ x) k (1 / (g : ℝ)) =
        ∑ i ∈ range (J + 1), localShiftedCoefficient G n H 1 z ℓ x i / (g : ℝ) ^ i := by
      simp only [truncationValue, normalizedShiftedOneVolumeSeries, PowerSeries.coeff_mk, hJ]
      apply sum_congr rfl
      intro i _
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hSum :
        |normalizedShiftedOneVolume G n H z ℓ x g -
          truncationValue (normalizedShiftedOneVolumeSeries G n H z ℓ x) k (1 / (g : ℝ))| =
        D * |localShiftedRatio G n H z ℓ x g - D⁻¹ *
          ∑ i ∈ range (J + 1), localShiftedCoefficient G n H 1 z ℓ x i / (g : ℝ) ^ i| := by
      rw [hPrefix, ← abs_of_pos hD, ← abs_mul, abs_of_pos hD, normalizedShiftedOneVolume]
      congr 1
      field_simp [hD.ne']
      dsimp [D]
      ring
    have hBound : |localShiftedRatio G n H z ℓ x g - D⁻¹ *
          ∑ i ∈ range (J + 1), localShiftedCoefficient G n H 1 z ℓ x i / (g : ℝ) ^ i| ≤
        A' ^ k / (g : ℝ) ^ (k + 1) * W ^ k * E := by
      simp only [pow_one] at hMain
      apply hMain.trans_eq
      simp only [show 1 + J + 1 = k + 1 by omega, hJ, show 2 * J + 2 = 2 * k by omega]
      dsimp [A', W, E]
      simp only [pow_mul, mul_pow, one_div]
      ring
    have h128 : 8 * Real.pi ^ 2 ≤ 128 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have h128pow : 128 * A' ^ k ≤ A ^ k := by
      have hpow := pow_le_pow_left₀ (by dsimp [A']; positivity) hAJ k
      calc
        _ ≤ 128 * A₀ ^ k := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ (128 : ℝ) ^ k * A₀ ^ k := mul_le_mul_of_nonneg_right
          (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg hA₀ _)
        _ = _ := by rw [hA]; exact (mul_pow _ _ _).symm
    rw [hSum]
    calc
      _ ≤ D * (A' ^ k / (g : ℝ) ^ (k + 1) * W ^ k * E) := mul_le_mul_of_nonneg_left hBound hD.le
      _ = (8 * Real.pi ^ 2 * A' ^ k) / (g : ℝ) ^ k * W ^ k * E := by
        dsimp [D]; rw [pow_succ]; field_simp [hgR.ne']; ring
      _ ≤ _ := by
        have h := (mul_le_mul_of_nonneg_right h128 (by positivity : 0 ≤ A' ^ k)).trans h128pow
        gcongr

end WP.V5.Spectral.RecordsProof
