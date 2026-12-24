import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelMean.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.MeasureTheory.Integral.Prod

/-! Genuine integrability of the actual logarithmic increment. The bounded
actual pair density is dominated on its true compact angular box; the
reflection gives the second log term. No integrability premise is added. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelMean
open Common StationaryLabelPair

def pairBox : Set (ℝ×ℝ) := Icc 0 Real.pi ×ˢ Icc 0 Real.pi

lemma measurableSet_pairBox : MeasurableSet pairBox := measurableSet_Icc.prod measurableSet_Icc

lemma actual_pair_box_domination : ∃ D : ℝ, 0<D ∧
    stationaryLabelLaw≤ENNReal.ofReal D • (volume.restrict pairBox) := by
  obtain ⟨D,hD,hbound⟩ := stationaryLabelDensity_bounded
  refine ⟨D,hD,?_⟩
  rw [actual_stationary_label_law]
  calc
    _ ≤ volume.withDensity (pairBox.indicator (fun _ => ENNReal.ofReal D)) := by
      apply withDensity_mono
      apply Filter.Eventually.of_forall
      intro ab
      by_cases hb : ab∈pairBox
      · rw [Set.indicator_of_mem hb]
        exact ENNReal.ofReal_le_ofReal (hbound ab.1 ab.2)
      · rw [Set.indicator_of_notMem hb]
        have hn : ¬(0≤ab.1 ∧ 0≤ab.2 ∧ ab.1+ab.2<Real.pi) := by
          intro h
          exact hb ⟨⟨h.1,by linarith [h.2.1,h.2.2]⟩,⟨h.2.1,by linarith [h.1,h.2.2]⟩⟩
        dsimp only [stationaryLabelDensity]
        rw [ite_eq_right hn,ENNReal.ofReal_zero]
    _ = _ := by rw [withDensity_indicator measurableSet_pairBox,withDensity_const]

lemma measurable_log_sin_first : Measurable (fun ab : ℝ×ℝ => Real.log (Real.sin ab.1)) :=
  Real.measurable_log.comp (Real.continuous_sin.measurable.comp measurable_fst)

lemma actual_log_sin_first_integrable :
    Integrable (fun ab : ℝ×ℝ => Real.log (Real.sin ab.1)) stationaryLabelLaw := by
  have hi : IntegrableOn (fun a : ℝ => Real.log (Real.sin a)) (Icc 0 Real.pi) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mp
      (intervalIntegrable_log_sin (a:=0) (b:=Real.pi))
  have hp : Integrable (fun ab : ℝ×ℝ => Real.log (Real.sin ab.1)) (volume.restrict pairBox) := by
    rw [pairBox,Measure.volume_eq_prod,←Measure.prod_restrict]
    exact hi.comp_fst _
  obtain ⟨D,_hD,hdom⟩ := actual_pair_box_domination
  exact (hp.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom

lemma actual_pair_strict_support : ∀ᵐ ab ∂stationaryLabelLaw,
    0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi := by
  rw [actual_printed_stationary_label_law,ae_withDensity_iff measurable_printed_density]
  apply ae_of_all
  intro ab hn
  by_contra h
  exact hn (by rw [printedStationaryLabelDensity,ite_eq_right h,ENNReal.ofReal_zero])

lemma actual_increment_log_difference_ae :
    (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2) =ᵐ[stationaryLabelLaw]
      (fun ab => 2*(Real.log (Real.sin ab.1)-Real.log (Real.sin (reflectPair ab).1))) := by
  filter_upwards [actual_pair_strict_support] with ab hab
  have hsa : Real.sin ab.1≠0 :=
    (Real.sin_pos_of_pos_of_lt_pi hab.1 (by linarith [hab.2.1,hab.2.2])).ne'
  have hsab : Real.sin (ab.1+ab.2)≠0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hab.1,hab.2.1]) hab.2.2).ne'
  unfold leftLabelIncrement reflectPair
  dsimp only
  rw [show Real.pi-ab.1-ab.2=Real.pi-(ab.1+ab.2) by ring,Real.sin_pi_sub,
    Real.log_div hsa hsab]

/-- Actual first moment is a finite expectation, not a zero Bochner fallback. -/
theorem actual_label_increment_integrable :
    Integrable (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2) stationaryLabelLaw := by
  have hc := actual_pair_reflection.integrable_comp_of_integrable actual_log_sin_first_integrable
  exact ((actual_log_sin_first_integrable.sub hc).const_mul 2).congr
    actual_increment_log_difference_ae.symm

end WP.V5.Brownian.BC.StationaryLabelMean
