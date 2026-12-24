import Papers.WP.Proof.Spectral.RegularizedVariationComponents.JordanMinimality

/-! Undo the strictly positive heat weight after taking the genuine finite
Jordan decomposition at time one. Domination by the original positive
Radon pair proves local finiteness; no local Jordan existence is assumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan

theorem weightedMeasure_zero (μ : Measure ℝ≥0) : weightedMeasure μ 0 = μ := by
  simp [weightedMeasure]

theorem weightedMeasure_add (μ : Measure ℝ≥0) (t u : ℝ) :
    weightedMeasure (weightedMeasure μ t) u = weightedMeasure μ (t + u) := by
  unfold weightedMeasure
  rw [← withDensity_mul μ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  change ENNReal.ofReal (Real.exp (-t * (x : ℝ))) *
      ENNReal.ofReal (Real.exp (-u * (x : ℝ))) = _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem weightedMeasure_inverse (μ : Measure ℝ≥0) (t : ℝ) :
    weightedMeasure (weightedMeasure μ t) (-t) = μ := by
  rw [weightedMeasure_add, add_neg_cancel, weightedMeasure_zero]

theorem weightedMeasure_mono {μ ν : Measure ℝ≥0} (h : μ ≤ ν) (t : ℝ) :
    weightedMeasure μ t ≤ weightedMeasure ν t := by
  apply Measure.le_iff.2
  intro A hA
  rw [weightedMeasure, weightedMeasure, withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono_measure h A) le_rfl

theorem unweightedJordan_positive_le
    (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure) :
    weightedMeasure (weightedSigned p 1 hp hn).toJordanDecomposition.posPart (-1) ≤
      p.1.toMeasure := by
  let _instPositive := weightedMeasure_finite p.1.toMeasure 1 hp
  let _instNegative := weightedMeasure_finite p.2.toMeasure 1 hn
  have hJ : (weightedSigned p 1 hp hn).toJordanDecomposition.posPart ≤
      weightedMeasure p.1.toMeasure 1 :=
    finiteJordan_positive_le (weightedMeasure p.1.toMeasure 1) (weightedMeasure p.2.toMeasure 1)
  simpa only [weightedMeasure_inverse] using weightedMeasure_mono hJ (-1)

theorem unweightedJordan_negative_le
    (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure) :
    weightedMeasure (weightedSigned p 1 hp hn).toJordanDecomposition.negPart (-1) ≤
      p.2.toMeasure := by
  let _instPositive := weightedMeasure_finite p.1.toMeasure 1 hp
  let _instNegative := weightedMeasure_finite p.2.toMeasure 1 hn
  have hJ : (weightedSigned p 1 hp hn).toJordanDecomposition.negPart ≤
      weightedMeasure p.2.toMeasure 1 :=
    finiteJordan_negative_le (weightedMeasure p.1.toMeasure 1) (weightedMeasure p.2.toMeasure 1)
  simpa only [weightedMeasure_inverse] using weightedMeasure_mono hJ (-1)

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
