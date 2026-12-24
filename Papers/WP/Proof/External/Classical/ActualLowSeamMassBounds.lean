import Papers.WP.Proof.External.Classical.ActualLowSeamComparison

/-! Low-dimensional quotient masses are positive and finite from the marked
partitions. Positivity rules out an infinite mass before conversion to reals. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open WP.V5.GenuineChildCut WP.V5.GenuineChildCut.OneBoundary MeasureTheory Set
open scoped ENNReal

/-- Finite nonzero mass on all low-dimensional stable slices. -/
theorem low_seam_mass_bounds
    {M : ∀ _g n : ℕ, (Fin n → ℝ) → Type} [∀ g n L, MeasurableSpace (M g n L)]
    (μ : ∀ g n L, Measure (M g n L))
    (ht : ∀ L : Fin 3 → ℝ, (∀ i, 0 ≤ L i) → μ 0 3 L univ = 1)
    (h4 : ∀ L : Fin 4 → ℝ, (∀ i, 0 ≤ L i) → FourMarkedSeams (μ 0 4 L) L)
    (h1 : ∀ L : Fin 1 → ℝ, (∀ i, 0 ≤ L i) → OneHoledSeams (μ 1 1 L) (L 0))
    (g n : ℕ) (L : Fin n → ℝ) (hs : Stable g n) (hL : ∀ i, 0 ≤ L i)
    (hd : dimension g n ≤ 1) :
    0 < μ g n L univ ∧ μ g n L univ ≠ ⊤ := by
  have hcases : (g = 0 ∧ n = 3) ∨ (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 1) := by
    unfold Stable at hs
    unfold dimension at hd
    omega
  have hp : 0 < (μ g n L univ).toReal := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ht L hL, ENNReal.toReal_one]
      exact zero_lt_one
    · obtain ⟨K, X, _, _, _, _, η, A, H, C, gap⟩ := h4 L hL
      rw [fourMarked_mass_of_seam_orbits A H C L gap, fourMarkedChannelMass_sum L (hL 0),
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    · obtain ⟨K, X, _, _, _, _, η, A, H, C, gap⟩ := h1 L hL
      rw [oneHoled_mass_of_seam_orbit A C (L 0) gap,
        original_one_holed_positive_coordinate_moment (L 0) (hL 0)]
      positivity
  constructor
  · exact pos_of_ne_zero fun h => hp.ne (by rw [h, ENNReal.toReal_zero])
  · exact fun h => hp.ne (by rw [h, ENNReal.toReal_top])

end WP.External.TopPairing
