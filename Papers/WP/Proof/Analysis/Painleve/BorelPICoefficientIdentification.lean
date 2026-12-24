import Papers.WP.Proof.Analysis.Painleve.IntegratedBorelCoefficients
import Papers.WP.Proof.Analysis.Painleve.RotatedNativeCoordinate
import Papers.WP.Proof.HigherOrder.PainleveFormalRecurrences

/-! Exact identification of the actual Borel coefficients with the original PI
rational table, retaining the native correction term and original action. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open WP.HigherOrder

def scaledPICoefficient (g : ℕ) : ℚ := zeroInstantonCoefficient g * (192 / 25 : ℚ) ^ g

lemma scaledPICoefficient_zero : scaledPICoefficient 0 = 1 := by
  simp [scaledPICoefficient]

lemma scaledPICoefficient_one : scaledPICoefficient 1 = -4 / 25 := by
  norm_num [scaledPICoefficient]

lemma scaledPICoefficient_recursion (g : ℕ) :
    scaledPICoefficient (g + 1) = (4 * (g : ℚ) ^ 2 - 4 / 25) * scaledPICoefficient g -
      (1 / 2 : ℚ) * ∑ i ∈ Finset.Icc 1 g,
        scaledPICoefficient i * scaledPICoefficient (g + 1 - i) := by
  have hs : (∑ i ∈ Finset.Icc 1 g,
      zeroInstantonCoefficient i * zeroInstantonCoefficient (g + 1 - i)) *
      (192 / 25 : ℚ) ^ (g + 1) =
        ∑ i ∈ Finset.Icc 1 g, scaledPICoefficient i * scaledPICoefficient (g + 1 - i) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi1,hig⟩ := Finset.mem_Icc.mp hi
    unfold scaledPICoefficient
    rw [mul_mul_mul_comm, ← pow_add, show i + (g + 1 - i) = g + 1 by omega]
  change zeroInstantonCoefficient (g + 1) * (192 / 25 : ℚ) ^ (g + 1) = _
  rw [zeroInstantonCoefficient_recursion, sub_mul, mul_assoc (1 / 2 : ℚ), hs]
  unfold scaledPICoefficient
  rw [pow_succ]
  ring

lemma scaledPICoefficient_two : scaledPICoefficient 2 = -392 / 625 := by
  have h := scaledPICoefficient_recursion 1
  norm_num [scaledPICoefficient_one] at h
  simpa only [neg_div] using h

/-- The two original native correction terms remove exactly g=0 and g=1
from the PI coefficient table, with no change of normalization. -/
def nativePICandidate (g : ℕ) : ℚ := if g ≤ 1 then 0 else scaledPICoefficient g

lemma nativePICandidate_eq_scaled {g : ℕ} (hg : 2 ≤ g) :
    nativePICandidate g = scaledPICoefficient g := by
  exact ite_eq_right (by omega)

lemma scaledPI_convolution_native (g : ℕ) (hg : 2 ≤ g) :
    (∑ i ∈ Finset.Icc 1 g, scaledPICoefficient i * scaledPICoefficient (g + 1 - i)) =
      (∑ i ∈ Finset.Icc 1 g, nativePICandidate i * nativePICandidate (g + 1 - i)) +
        scaledPICoefficient 1 * scaledPICoefficient g +
          scaledPICoefficient g * scaledPICoefficient 1 := by
  calc
    _ = ∑ i ∈ Finset.Icc 1 g,
        ((nativePICandidate i * nativePICandidate (g + 1 - i)) +
          (if i = 1 then scaledPICoefficient 1 * scaledPICoefficient g else 0) +
          (if i = g then scaledPICoefficient g * scaledPICoefficient 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi1,hig⟩ := Finset.mem_Icc.mp hi
      by_cases he : i = 1
      · subst i
        simp [nativePICandidate, show g + 1 - 1 = g by omega, show ¬g ≤ 1 by omega,
          show (1 : ℕ) ≠ g by omega]
      · by_cases he' : i = g
        · subst i
          simp [nativePICandidate, show g + 1 - g = 1 by omega, show ¬g ≤ 1 by omega,
            show g ≠ 1 by omega]
        · simp only [ite_eq_right he, ite_eq_right he', add_zero]
          rw [nativePICandidate_eq_scaled (by omega : 2 ≤ i),
            nativePICandidate_eq_scaled (by omega : 2 ≤ g + 1 - i)]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [show 1 ≤ g by omega]

lemma nativePICandidate_recursion (g : ℕ) :
    nativePICandidate (g + 1) = 4 * (g : ℚ) ^ 2 * nativePICandidate g -
      (1 / 2 : ℚ) * ∑ i ∈ Finset.Icc 1 g, nativePICandidate i * nativePICandidate (g + 1 - i) -
      if g = 1 then 392 / 625 else 0 := by
  by_cases hg0 : g = 0
  · subst g
    norm_num [nativePICandidate]
  by_cases hg1 : g = 1
  · subst g
    norm_num [nativePICandidate, scaledPICoefficient_two]
  have hg : 2 ≤ g := by omega
  rw [nativePICandidate_eq_scaled (by omega : 2 ≤ g + 1), scaledPICoefficient_recursion,
    scaledPI_convolution_native g hg, scaledPICoefficient_one,
    nativePICandidate_eq_scaled hg, ite_eq_right hg1]
  ring

lemma nativePICandidate_eq_actual : nativePICandidate = nativeOddCoefficient := by
  apply nativeOddCoefficient_unique
  · simp [nativePICandidate]
  · exact nativePICandidate_recursion

theorem nativeOddCoefficient_eq_PI {g : ℕ} (hg : 2 ≤ g) :
    nativeOddCoefficient g = zeroInstantonCoefficient g * (192 / 25 : ℚ) ^ g := by
  rw [← nativePICandidate_eq_actual, nativePICandidate_eq_scaled hg]
  rfl

/-- Exact all-order identification on the original action normalization. -/
theorem coefficient_odd_factorial_eq_PI {g : ℕ} (hg : 2 ≤ g) :
    (coefficient (2 * g - 1) : ℂ) * ((2 * g - 1).factorial : ℂ) =
      (zeroInstantonCoefficient g : ℂ) * (PainleveRotatedNative.action : ℂ) ^ (2 * g) := by
  have h := congrArg (fun q : ℚ => (q : ℂ)) (nativeOddCoefficient_eq_PI hg)
  change ((coefficient (2 * g - 1) * ((2 * g - 1).factorial : ℚ) : ℚ) : ℂ) = _ at h
  push_cast at h
  rw [pow_mul, ← Complex.ofReal_pow, PainleveRotatedNative.action_sq]
  norm_num at h ⊢
  exact h

end WP.Analysis.PainleveBorel
