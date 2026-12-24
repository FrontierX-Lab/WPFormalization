import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.SourceTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMartingale.PartialSums

/-! Actual fixed-start post-first moments and row conditions, transported by
the genuinely proved whole-trajectory domination; no weak-limit transfer. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.FixedStartMartingale
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open StationaryConditionalMean ActualPoissonAdapter StationaryPath StationaryMartingale FixedStartTail

lemma actual_post_first_increment_memLp (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure) (n : ℕ) :
    MemLp (pathIncrement g n) 2 (postFirstRawLaw θ) := by
  obtain ⟨_C,_hC,h⟩ := actual_post_first_path_dominated
  exact MemLp.mono_measure (h θ)
    ((actual_path_increment_memLp g hg hL2 n).smul_measure ENNReal.ofReal_ne_top)

lemma actual_post_first_row_zero (θ : SpineType) (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ a ∂actualStationaryMeasure,
      g a-(∫ b, g b ∂actualSpineKernel a)=conditionalMean a) (n : ℕ) :
    ∀ᵐ ω ∂postFirstRawLaw θ,
      Integrable (fun t => chainIncrement g (ω n,t)) (fullStepKernel (ω n)) ∧
        (∫ t, chainIncrement g (ω n,t) ∂fullStepKernel (ω n))=0 := by
  have hz := actual_chain_row_zero g hg hL2 hP
  rw [←actual_stationary_full_step_marginal n] at hz
  exact (actual_post_first_path_absolutelyContinuous θ).ae_le
    (ae_of_ae_map (measurable_pi_apply n).aemeasurable hz)

lemma actual_post_first_sum_integrable (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure) (n : ℕ) :
    Integrable (martingaleSum g n) (postFirstRawLaw θ) := by
  exact integrable_finsetSum (Finset.range n) (fun i _ =>
    (actual_post_first_increment_memLp θ g hg hL2 i).integrable (by norm_num))

end WP.V5.Brownian.BC.FixedStartMartingale
