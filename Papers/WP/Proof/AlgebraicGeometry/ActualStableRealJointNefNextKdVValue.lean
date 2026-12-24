import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVLabel

/-! Specialize a time series at a finite exponential background. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def timeValue (M : ℕ) (f : TimeSeries) : ℝ :=
  ∑ l ∈ backgroundVectors (M + 1) M M,
    labelledCoefficient ((backgroundDegrees l).map Int.ofNat) f *
      ∏ i, (closedBackgroundTime M 0 i) ^ (l i) / (l i).factorial

theorem timeValue_add (M : ℕ) (f g : TimeSeries) :
    timeValue M (f + g) = timeValue M f + timeValue M g := by
  simp only [timeValue, labelledCoefficient_add, add_mul, Finset.sum_add_distrib]

theorem timeValue_sub (M : ℕ) (f g : TimeSeries) :
    timeValue M (f - g) = timeValue M f - timeValue M g := by
  simp only [timeValue, labelledCoefficient_sub, sub_mul, Finset.sum_sub_distrib]

theorem timeValue_const (M : ℕ) (n : ℕ) (f : TimeSeries) :
    timeValue M (n * f) = (n : ℝ) * timeValue M f := by
  have he : (n : TimeSeries) = MvPowerSeries.C (n : ℚ) :=
    (map_natCast (MvPowerSeries.C : ℚ →+* TimeSeries) n).symm
  simp only [timeValue, he, labelledCoefficient_C_mul, Rat.cast_natCast,
    mul_assoc, Finset.mul_sum]

theorem background_total {M : ℕ} (l : Fin (M + 1) → ℕ)
    (hl : l ∈ backgroundVectors (M + 1) M M) :
    ((backgroundDegrees l).map Int.ofNat).sum =
      (M : ℤ) + ((backgroundDegrees l).map Int.ofNat).length := by
  have hm : backgroundDegree l = M := (Finset.mem_filter.mp hl).2
  rw [sum_map_int, List.length_map, background_dimension_general, hm]
  omega

theorem timeValue_desc (P : PsiTheory) {f : TimeSeries} {d : List ℤ}
    (hf : TimeDesc f d) (hd : ∀ i ∈ d, 0 ≤ i) {g M : ℕ}
    (hm : d.sum + (M : ℤ) = 3 * (g : ℤ) - 3 + d.length) :
    timeValue M f = normalized P g (d.map Int.toNat) 0 := by
  have h := finiteBackgroundAmplitude_signed_normalized_closed P g d 0 ⟨le_rfl,y₀_pos.le⟩
    M M M (by omega) le_rfl hm
  rw [ite_eq_left hd] at h
  rw [← h, timeValue, finiteBackgroundAmplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [hf, psi_eq_tauPsi, tauPsi_eq_of_dimension, mul_assoc]
  have h' := background_total l hl
  rw [List.sum_append, List.length_append]
  omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
