import Papers.WP.Proof.Spectral.RegularizedVariationComponents.LocalPair

/-! Every positive-time weighted local part is the genuine corresponding
finite Jordan part. Consequently the original local Jordan variation has
exactly the previously bounded heat-weighted total mass. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan

theorem localJordanPair_weighted_parts (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure)
    (t : ℝ)
    (htp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (htn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    (weightedSigned p t htp htn).toJordanDecomposition.posPart =
        weightedMeasure (localJordanPair p hp hn).1.toMeasure t ∧
      (weightedSigned p t htp htn).toJordanDecomposition.negPart =
        weightedMeasure (localJordanPair p hp hn).2.toMeasure t := by
  let q := localJordanPair p hp hn
  have hq := localJordanPair_heat_integrable p hp hn t htp htn
  let _instPositive := weightedMeasure_finite q.1.toMeasure t hq.1
  let _instNegative := weightedMeasure_finite q.2.toMeasure t hq.2
  let J : JordanDecomposition ℝ≥0 := {
    posPart := weightedMeasure q.1.toMeasure t
    negPart := weightedMeasure q.2.toMeasure t
    mutuallySingular := (localJordanPair_mutuallySingular p hp hn).mono_ac
      (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _) }
  have he : weightedSigned q t hq.1 hq.2 = weightedSigned p t htp htn :=
    weightedSigned_eq_of_same_source q p (localJordanPair_represents p hp hn) t
      hq.1 hq.2 htp htn
  have hJ : (weightedSigned p t htp htn).toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq (he.symm.trans (show
      weightedSigned q t hq.1 hq.2 = J.toSignedMeasure from rfl))
  exact ⟨congrArg JordanDecomposition.posPart hJ, congrArg JordanDecomposition.negPart hJ⟩

theorem localJordanPair_negative_heat (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure)
    (t : ℝ)
    (htp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (htn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    (∫ x, Real.exp (-t * (x : ℝ)) ∂(localJordanPair p hp hn).2.toMeasure) =
      (weightedSigned p t htp htn).toJordanDecomposition.negPart.real univ := by
  rw [(localJordanPair_weighted_parts p hp hn t htp htn).2,
    weightedMeasure_real_univ _ t (localJordanPair_heat_integrable p hp hn t htp htn).2]

theorem localJordanPair_variation_heat (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure)
    (t : ℝ)
    (htp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (htn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    (∫ x, Real.exp (-t * (x : ℝ)) ∂((localJordanPair p hp hn).1.toMeasure +
      (localJordanPair p hp hn).2.toMeasure)) =
        (weightedSigned p t htp htn).totalVariation.real univ := by
  have hq := localJordanPair_heat_integrable p hp hn t htp htn
  have hJ := localJordanPair_weighted_parts p hp hn t htp htn
  rw [integral_add_measure hq.1 hq.2, SignedMeasure.totalVariation,
    measureReal_add_apply, hJ.1, hJ.2,
    weightedMeasure_real_univ _ t hq.1, weightedMeasure_real_univ _ t hq.2]

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
