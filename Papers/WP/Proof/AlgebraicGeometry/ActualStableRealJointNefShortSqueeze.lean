import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropGenus

/-! Exact finite checks for the disconnected convolution in genera 24 through 29. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

private def shortU (g : ℕ) : ℚ :=
  (oddFactorial (3 * g - 2) : ℚ) / (24 ^ g * g.factorial)

private def shortR (g : ℕ) : ℚ := (6 * g - 1 : ℚ) * shortU g

private def shortM (g : ℕ) : ℚ :=
  (∑ h ∈ Finset.Icc 1 (g - 1), (if h ≤ g - h then 3 * h - 1 else 3 * (g - h : ℕ) - 2 : ℚ)
    * shortR h * shortR (g - h)) / shortU g

private def shortT (g : ℕ) : ℚ :=
  (∑ h ∈ Finset.Icc 2 (g - 1), (3 * (min h (g + 1 - h) : ℕ) - 3 : ℚ)
    * shortU h * shortU (g + 1 - h)) / shortU g

private theorem shortM_eq (g : ℕ) : (shortM g : ℝ) = crossM g := by
  simp [shortM, crossM, shortR, shortU, crossR, crossU, apply_ite]

private theorem shortT_eq (g : ℕ) : (shortT g : ℝ) = crossT g := by
  simp [shortT, crossT, shortU, crossU]

private theorem short_values {g : ℕ} (hg : 24 ≤ g) (hl : g < 30) :
    shortM g ≤ 55651 / 1000000 ∧ shortT g ≤ 10711 / 10000000 := by
  interval_cases g <;> decide +kernel

theorem short_cross_squeeze {g : ℕ} (hg : 24 ≤ g) {G : ℝ}
    (h₁ : -(151 / 100) * crossM g - (32 / 9) * (207 / 50) * crossT g ≤ G)
    (h₂ : G ≤ (151 / 50) * crossM g) : -(1 / 10) ≤ G ∧ G ≤ 6 / 25 := by
  by_cases hl : 30 ≤ g
  · apply cross_squeeze hl
    · linarith [crossM_nonneg g, crossT_nonneg g]
    · linarith [crossM_nonneg g]
  obtain ⟨hm, ht⟩ := short_values hg (lt_of_not_ge hl)
  have hM : crossM g ≤ 55651 / 1000000 := by
    rw [← shortM_eq]
    simpa using (Rat.cast_le (K := ℝ)).mpr hm
  have hT : crossT g ≤ 10711 / 10000000 := by
    rw [← shortT_eq]
    simpa using (Rat.cast_le (K := ℝ)).mpr ht
  constructor <;> linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
