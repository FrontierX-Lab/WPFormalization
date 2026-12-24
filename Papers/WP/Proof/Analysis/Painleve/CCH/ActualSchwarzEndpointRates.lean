import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzZeroEndpointRate
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalSchwarzLocalGeometry

/-! The two literal endpoint errors in paper (68), on the whole incoming
upper domain, with a common positive radius and coefficient exactly one. -/
noncomputable section
namespace WP.Analysis.PainleveEndpointRates
open Complex Set Filter Metric
open PainleveOriginalSchwarz PainleveActualHat PainleveNote9FullDomain
open PainleveSchwarzMiddle PainleveGlobalPeriods
open scoped Topology

lemma periodReflection_endpoint_norm (s : ℂ) :
    ‖periodReflection s‖ = ‖s + 4 / 3‖ := by
  have he : periodReflection s = -star (s + 4 / 3) := by
    simp [periodReflection]
    ring
  rw [he, norm_neg, norm_star]

lemma near_minus_mem_reflectionLens {s : ℂ} (hi : 0 < s.im)
    (hs : ‖s + 4 / 3‖ < 1) : s ∈ reflectionLens := by
  have hn : ‖s‖ ≤ ‖s + 4 / 3‖ + 4 / 3 := by
    have h := norm_sub_le (s + (4 / 3 : ℂ)) (4 / 3 : ℂ)
    norm_num only [show s + (4 / 3 : ℂ) - 4 / 3 = s by ring,
      norm_div, Complex.norm_ofNat] at h
    exact h
  refine ⟨⟨hi, by linarith⟩, ⟨by rwa [periodReflection_im], ?_⟩⟩
  rw [periodReflection_endpoint_norm]
  linarith

/-- The negative-endpoint error is the exact conjugate of the zero-endpoint error. -/
lemma reflected_endpoint_error {s : ℂ} (hs : s ∈ reflectionLens) :
    originalSchwarzMap s - 1 - endpointSlope * (s + 4 / 3) =
      -star (originalSchwarzMap (periodReflection s) + endpointSlope * periodReflection s) := by
  rw [originalSchwarz_static_reflection hs]
  simp [endpointSlope, periodReflection]
  ring

/-- One common cutoff, the original signs, and no angular restriction beyond Im(s)>0. -/
theorem originalSchwarz_endpoint_rates :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100 ∧ ∀ s : ℂ, 0 < s.im →
      (‖s‖ < 2 * η →
        ‖originalSchwarzMap s + endpointSlope * s‖ ≤ ‖s‖ ^ (3 / 2 : ℝ)) ∧
      (‖s + 4 / 3‖ < 2 * η →
        ‖originalSchwarzMap s - 1 - endpointSlope * (s + 4 / 3)‖ ≤
          ‖s + 4 / 3‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨δ, hδ, hsmall, hzero⟩ := originalSchwarz_zero_endpoint_rate
  let η := min (δ / 4) (1 / 200)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηδ : η ≤ δ / 4 := min_le_left _ _
  have hηsmall : η ≤ 1 / 200 := min_le_right _ _
  have h2δ : 2 * η ≤ δ := by linarith
  refine ⟨η, hη, by linarith, ?_⟩
  intro s hi
  constructor
  · intro hs
    exact hzero s hi (hs.trans_le h2δ)
  · intro hs
    have hlens := near_minus_mem_reflectionLens hi (by linarith)
    rw [reflected_endpoint_error hlens, norm_neg, norm_star]
    have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
    have hp := hzero (periodReflection s) hΦ (by
      rw [periodReflection_endpoint_norm]
      exact hs.trans_le h2δ)
    rwa [periodReflection_endpoint_norm] at hp

/-- The same two estimates apply to the genuine global period quotient, via Omega. -/
theorem globalOriginalSchwarz_endpoint_rates :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100 ∧ ∀ s : ℂ, 0 < s.im →
      (‖s‖ < 2 * η →
        ‖globalOriginalSchwarz s + endpointSlope * s‖ ≤ ‖s‖ ^ (3 / 2 : ℝ)) ∧
      (‖s + 4 / 3‖ < 2 * η →
        ‖globalOriginalSchwarz s - 1 - endpointSlope * (s + 4 / 3)‖ ≤
          ‖s + 4 / 3‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨η, hη, hsmall, hlocal⟩ := originalSchwarz_endpoint_rates
  refine ⟨η, hη, hsmall, ?_⟩
  intro s hi
  constructor
  · intro hs
    have hΩ : s ∈ note9FullDomain := ⟨hi, by linarith⟩
    rw [globalOriginalSchwarz_eq_local hΩ]
    exact (hlocal s hi).1 hs
  · intro hs
    have hΩ := (near_minus_mem_reflectionLens hi (by linarith : ‖s + 4 / 3‖ < 1)).1
    rw [globalOriginalSchwarz_eq_local hΩ]
    exact (hlocal s hi).2 hs

/-- The real-norm power is exactly the modulus of the paper's complex power. -/
theorem norm_complex_three_halves (s : ℂ) :
    ‖s ^ (3 / 2 : ℂ)‖ = ‖s‖ ^ (3 / 2 : ℝ) := by
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
    Complex.norm_cpow_real s (3 / 2 : ℝ)

/-- Literal paper (68) for the same actual global quotient; no global univalence asserted. -/
theorem actual_paper68_endpoint_rates :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100 ∧ ∀ s : ℂ, 0 < s.im →
      (‖s‖ < 2 * η →
        ‖globalOriginalSchwarz s + (5 * (Real.pi : ℂ) * I / 24) * s‖ ≤
          ‖s ^ (3 / 2 : ℂ)‖) ∧
      (‖s + 4 / 3‖ < 2 * η →
        ‖globalOriginalSchwarz s - 1 - (5 * (Real.pi : ℂ) * I / 24) * (s + 4 / 3)‖ ≤
          ‖(s + 4 / 3) ^ (3 / 2 : ℂ)‖) := by
  obtain ⟨η, hη, hsmall, hrate⟩ := globalOriginalSchwarz_endpoint_rates
  refine ⟨η, hη, hsmall, ?_⟩
  intro s hi
  simpa only [norm_complex_three_halves, endpointSlope] using hrate s hi

end WP.Analysis.PainleveEndpointRates
