import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartWhitt.Bracket
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryCorrectedFCLT.Inputs
import Papers.WP.Proof.Probability.V5SpineClassical.J1Facts
import Papers.WP.Proof.Probability.V5SpineClassical.Whitt

/-! OWN actual Whitt application for ALL fixed initial angles, with one
common genuine corrector and variance. Original Source first-tail law, not
an arbitrary new probability model. Original raw initial term remains separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace WP.V5.Brownian.BC.FixedStartWhitt
open Common SpineKernel StationaryPath StationaryMartingale StationaryBracket
open StationaryCorrectedFCLT FixedStartTail FixedStartMartingale
open WP.Probability.SpineClassicalProposal WP.Probability.SpineStepPath

theorem actual_all_fixed_post_corrected_fclt :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧ 0 < varianceScale g ∧
      ∀ (θ : SpineType) (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time,
            (Z ω).val t=varianceScale g*B ⟨t.val,t.property.1⟩ ω) →
          WP.Probability.LawConverges (fun _ : ℕ => postFirstRawLaw θ)
            (fun n => stepPath (pathIncrement g) n) νB Z := by
  obtain ⟨g,hg,hL2,hM,_hDs⟩ := actual_all_fixed_post_martingale_exists
  refine ⟨g,hg,hL2,actual_varianceScale_pos g hg hL2,?_⟩
  intro θ ΩB _ νB hν B hB Z hZ hrepr
  have hjump (T : ℝ) (hT : 0 < T) := actual_post_first_maximum_jump θ g hg hL2 T hT.le
  have hbracket (t : ℝ) (ht : 0 < t) :
      (∀ n : ℕ, AEMeasurable (scaledBracket (pathIncrement g) n t) (postFirstRawLaw θ)) ∧
      WP.Probability.LawConverges (fun _ : ℕ => postFirstRawLaw θ)
        (fun n => scaledBracket (pathIncrement g) n t)
        (Measure.dirac ()) (fun _ : Unit => (varianceScale g)^2*t) := by
    refine ⟨fun n => (measurable_actual_bracket g hg n t).aemeasurable,?_⟩
    simpa only [actual_varianceScale_sq g hg hL2] using actual_post_first_bracket_law θ g hg hL2 t ht.le
  exact WP.Probability.SpineClassical.classical_whitt_discrete
    WP.Probability.SpineClassical.classical_j1_facts
    (fun _ : ℕ => Trajectory) (fun _ : ℕ => postFirstRawLaw θ) (fun _ => inferInstance)
    (fun _ => historyFiltration) (fun _ => pathIncrement g) (fun _ => hM θ)
    (fun n => stepPath (pathIncrement g) n)
    (fun n => (actual_corrected_path_measurable g hg n).aemeasurable)
    (fun n ω t => stepPath_val (pathIncrement g) n ω t)
    (varianceScale g) (actual_varianceScale_pos g hg hL2).le hjump hbracket
    ΩB νB hν B hB Z hZ hrepr

end WP.V5.Brownian.BC.FixedStartWhitt
