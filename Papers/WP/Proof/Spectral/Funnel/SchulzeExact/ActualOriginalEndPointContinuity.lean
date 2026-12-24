import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndCyclicArea
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane

/-! All exact end charts vary continuously on the same compact retained
physical band. Every full fixed signed chart is measurable. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightArea WP.V5.Stage1.FermiCollar

/-- The common marked and ordinary original compact bands use the
same positive-area joint continuity through the true cusp endpoint. -/
theorem continuousOn_actual_original_end_point_retained (j : Fin 3) :
    ContinuousOn (fun p : ℝ≥0 × (ℝ × ℝ) => actualOriginalEndPoint p.1 j p.2) {p | 0 < p.2.1} := by
  induction j using Fin.lastCases with
  | last =>
    simpa only [actualOriginalEndPoint,Fin.lastCases_last] using
      continuousOn_literalMarkedMeasuredPoint_retained
  | cast i =>
    simpa only [actualOriginalEndPoint,Fin.lastCases_castSucc] using
      continuousOn_literalOrdinaryMeasuredPoint i

private theorem measurable_reciprocal_upper_point :
    Measurable (fun x : ℝ × ℝ => UpperHalfPlane.ofComplex ⟨x.2,x.1⁻¹⟩) :=
  original_ofComplex_measurable.comp (Complex.measurableEquivRealProd.symm.measurable.comp
    (measurable_snd.prodMk measurable_fst.inv))

/-- The exact original point maps are measurable on the full fixed
physical area plane, including the unused nonpositive cusp half. -/
theorem measurable_actual_original_end_point (s : ℝ≥0) (j : Fin 3) :
    Measurable (actualOriginalEndPoint s j) := by
  induction j using Fin.lastCases with
  | last =>
    change Measurable (literalMarkedMeasuredPoint s)
    by_cases hs : 0 < s.val
    · let E : (ℝ × ℝ) ≃ₜ ℍ := (pinchingAreaHomeomorph s.val hs.ne').symm.trans
        ((physicalFermiHomeomorph s.val hs.ne').trans
          (Homeomorph.smul (literalPositivePinchingFermiFrame s.val hs)))
      have h : literalMarkedMeasuredPoint s = E := funext fun x => dite_eq_left hs
      rw [h]
      exact E.continuous.measurable
    · rw [show literalMarkedMeasuredPoint s =
          (fun x => literalPinchingEndpointFrame • UpperHalfPlane.ofComplex ⟨x.2,x.1⁻¹⟩) from
        funext fun _ => dite_eq_right hs]
      exact (Homeomorph.smul literalPinchingEndpointFrame).continuous.measurable.comp
        measurable_reciprocal_upper_point
  | cast i =>
    rw [show actualOriginalEndPoint s i.castSucc = literalOrdinaryMeasuredPoint s i from
      by
        funext x
        rw [actualOriginalEndPoint,Fin.lastCases_castSucc]]
    exact (Homeomorph.smul (originalOrdinaryCuspFrame s i)).continuous.measurable.comp
      measurable_reciprocal_upper_point

end WP.V5.Spectral.SchulzeExact
