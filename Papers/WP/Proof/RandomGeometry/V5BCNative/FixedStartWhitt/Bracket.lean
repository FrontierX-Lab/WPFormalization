import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartWhitt.Maxima
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.DiracLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryCorrectedFCLT.Witness

/-! Finite domination transfers the constant bracket limit in probability.
Every individually fixed t>=0 is retained; this is not transfer of a general
nonconstant weak limit by measure domination. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.FixedStartWhitt
open Common SpineKernel StationaryPath StationaryMartingale StationaryBracket FixedStartTail
open WP.Probability.SpineClassicalProposal

theorem actual_post_first_bracket_ae (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂postFirstRawLaw θ, Tendsto (fun n => scaledBracket (pathIncrement g) n t ω)
      atTop (𝓝 (t*stationaryVariance g)) :=
  (actual_post_first_path_absolutelyContinuous θ).ae_le (actual_optional_bracket_ae g hg hL2 t ht)

theorem actual_post_first_bracket_law (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure) (t : ℝ) (ht : 0 ≤ t) :
    WP.Probability.LawConverges (fun _ : ℕ => postFirstRawLaw θ)
      (fun n => scaledBracket (pathIncrement g) n t)
      (Measure.dirac ()) (fun _ : Unit => stationaryVariance g*t) := by
  obtain ⟨C, _hC, hDom⟩ := actual_post_first_path_dominated
  have hBr : TendstoInMeasure (postFirstRawLaw θ) (fun n => scaledBracket (pathIncrement g) n t)
      atTop (fun _ : Trajectory => t*stationaryVariance g) := by
    intro ε hε
    let E (n : ℕ) : Set Trajectory :=
      {ω | ε ≤ edist (scaledBracket (pathIncrement g) n t ω) (t*stationaryVariance g)}
    have hStat : Tendsto (fun n => stationaryRawLaw (E n)) atTop (𝓝 0) :=
      actual_optional_bracket_inMeasure g hg hL2 t ht ε hε
    have hBound : Tendsto (fun n => ENNReal.ofReal (C/H θ.val) * stationaryRawLaw (E n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hStat (Or.inr ENNReal.ofReal_ne_top :
          (0 : ENNReal) ≠ 0 ∨ ENNReal.ofReal (C/H θ.val) ≠ ⊤)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    · exact fun _ => zero_le
    · intro n
      simpa only [Measure.smul_apply, smul_eq_mul] using Measure.le_iff'.mp (hDom θ) (E n)
  have hD := hBr.tendstoInDistribution (fun n => (measurable_actual_bracket g hg n t).aemeasurable)
  have hL := (WP.Probability.lawConverges_iff_tendstoInDistribution
    (fun _ : ℕ => postFirstRawLaw θ) (fun n => scaledBracket (pathIncrement g) n t)
    (postFirstRawLaw θ) (fun _ : Trajectory => t*stationaryVariance g)
    (fun n => (measurable_actual_bracket g hg n t).aemeasurable) aemeasurable_const).mpr hD
  intro f
  simpa only [integral_const,probReal_univ,one_smul,integral_dirac,mul_comm] using hL f

end WP.V5.Brownian.BC.FixedStartWhitt
