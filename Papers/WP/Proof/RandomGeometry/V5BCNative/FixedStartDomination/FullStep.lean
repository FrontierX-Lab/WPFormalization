import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartDomination.Measures
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryFullStep.Carrier

/-! The next COMPLETE decorated step, with all side trees and both Bool
orientations retained, is genuinely dominated after one transition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.FixedStartDomination
open Common SpineKernel StationaryFullStep StationaryNoncoboundary StationaryLabelPair
open WP.V5.Brownian.TerminalDictionary

lemma kernel_comp_mono_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) {μ ν : Measure α} (h : μ ≤ ν) : κ ∘ₘ μ ≤ κ ∘ₘ ν := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.bind_apply hA κ.aemeasurable,Measure.bind_apply hA κ.aemeasurable]
  exact lintegral_mono' h le_rfl

lemma actual_one_step_full_law (θ : SpineType) :
    fullStepKernel ∘ₘ actualStepKernel θ=actualStepKernel ∘ₘ actualSpineKernel θ := by
  rw [fullStepKernel_comp,actual_step_nextAngle_map]

/-- No tree/orientation projection replaces the compared complete-state law. -/
theorem actual_next_full_step_dominated : ∃ C : ℝ, 0 < C ∧
    ∀ θ : SpineType, fullStepKernel ∘ₘ actualStepKernel θ ≤
      ENNReal.ofReal (C/H θ.val) • stationaryStepLaw := by
  obtain ⟨C,hC,h⟩ := actualSpineKernel_fixed_start_dominated
  refine ⟨C,hC,?_⟩
  intro θ
  rw [actual_one_step_full_law]
  calc
    _ ≤ actualStepKernel ∘ₘ (ENNReal.ofReal (C/H θ.val) • actualStationaryMeasure) :=
      kernel_comp_mono_measure actualStepKernel (h θ)
    _ = _ := Measure.comp_smul _

theorem actual_next_full_step_absolutelyContinuous (θ : SpineType) :
    fullStepKernel ∘ₘ actualStepKernel θ ≪ stationaryStepLaw := by
  obtain ⟨_C,_hC,h⟩ := actual_next_full_step_dominated
  exact Measure.absolutelyContinuous_of_le_smul (h θ)

end WP.V5.Brownian.BC.FixedStartDomination
