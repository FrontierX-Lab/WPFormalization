import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartMartingale.ConditionalMean

/-! One and the same genuine actual corrector works for EVERY fixed initial
angle, including0, on the whole original Source post-first trajectory law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.FixedStartMartingale
open Common SpineKernel StationaryPath StationaryMartingale StationaryConditionalMean
open ActualPoissonAdapter FixedStartTail

theorem actual_post_first_corrected_martingale (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ a ∂actualStationaryMeasure,
      g a-(∫ b, g b ∂actualSpineKernel a)=conditionalMean a) :
    Martingale (martingaleSum g) historyFiltration (postFirstRawLaw θ) := by
  apply martingale_of_condExp_sub_eq_zero_nat (martingaleSum_stronglyAdapted g hg)
    (actual_post_first_sum_integrable θ g hg hL2)
  intro n
  rw [martingaleSum_succ_sub]
  exact actual_post_first_increment_condExp_zero θ g hg hL2 hP n

/-- Actual Poisson inputs are supplied; no conditional-row or martingale
conclusion is introduced as a Source field. The corrector precedes theta. -/
theorem actual_all_fixed_post_martingale_exists :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
      (∀ θ : SpineType, Martingale (martingaleSum g) historyFiltration (postFirstRawLaw θ)) ∧
      (∀ (θ : SpineType) (n : ℕ), MemLp (pathIncrement g n) 2 (postFirstRawLaw θ)) := by
  obtain ⟨g,hg,hL2,_hg0,hP,_hrow,_hD,_hpos⟩ := actual_stationary_corrector_inputs
  exact ⟨g,hg,hL2,fun θ => actual_post_first_corrected_martingale θ g hg hL2 hP,
    fun θ n => actual_post_first_increment_memLp θ g hg hL2 n⟩

end WP.V5.Brownian.BC.FixedStartMartingale
