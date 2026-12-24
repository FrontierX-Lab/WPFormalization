import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchySignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! Integration against the actual signed Cauchy leading measure. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 2500000 in
-- The signed integral reduces to the density formulas for both positive measures.
private theorem signed_density_integral
    (w f : ℝ → ℝ) (hw : Integrable w) (hf : Measurable f)
    (K : ℝ) (hB : ∀ x, ‖f x‖ ≤ K) :
    (∫ᵛ x, f x ∂<•((volume : Measure ℝ).withDensityᵥ w)) = ∫ x, w x * f x := by
  let P (x : ℝ) := ENNReal.ofReal (w x)
  let N (x : ℝ) := ENNReal.ofReal (-w x)
  let μP := (volume : Measure ℝ).withDensity P
  let μN := (volume : Measure ℝ).withDensity N
  let : IsFiniteMeasure μP := isFiniteMeasure_withDensity_ofReal hw.2
  let : IsFiniteMeasure μN := isFiniteMeasure_withDensity_ofReal hw.neg.2
  have hP : AEMeasurable P (volume : Measure ℝ) :=
    hw.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hN : AEMeasurable N (volume : Measure ℝ) :=
    hw.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hIP : μP.toSignedMeasure.Integrable f := by
    change Integrable f μP.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hB)
  have hIN : μN.toSignedMeasure.Integrable f := by
    change Integrable f μN.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hB)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hw]
  change (∫ᵛ x, f x ∂<•(μP.toSignedMeasure - μN.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure hIP hIN,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  change (∫ x, f x ∂(volume : Measure ℝ).withDensity P) -
      (∫ x, f x ∂(volume : Measure ℝ).withDensity N) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hP (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hN (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hPos : Integrable (fun x => (P x).toReal) := by
    simpa [P, ENNReal.toReal_ofReal'] using hw.pos_part
  have hNeg : Integrable (fun x => (N x).toReal) := by
    simpa [N, ENNReal.toReal_ofReal'] using hw.neg.pos_part
  simp only [smul_eq_mul]
  rw [← integral_sub (hPos.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hB))
    (hNeg.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hB))]
  apply integral_congr_ae
  filter_upwards with x
  rw [← sub_mul]
  congr 1
  simp only [P, N, ENNReal.toReal_ofReal']
  rcases le_total 0 (w x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

set_option maxHeartbeats 2500000 in
-- This evaluates the vector measure integral for both the atom and the density.
/-- A bounded measurable test sees the literal endpoint atom and continuous density. -/
theorem leading_cauchy_measure_integral
    (f : ℝ → ℝ) (hf : Measurable f) (K : ℝ) (hB : ∀ x, ‖f x‖ ≤ K) :
    (∫ᵛ x, f x ∂<•leadingCauchyMeasure) =
      (1/2 : ℝ) * f 0 + ∫ x, leadingCauchyDensity x * f x := by
  let D := (volume : Measure ℝ).withDensityᵥ leadingCauchyDensity
  let A := (Measure.dirac (0:ℝ)).toSignedMeasure
  have hA : A.Integrable f := by
    change Integrable f A.variation
    change Integrable f (Measure.dirac (0:ℝ)).toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hB)
  have hD : D.Integrable f := by
    change Integrable f D.variation
    let : IsFiniteMeasure D.variation := by
      change IsFiniteMeasure (((volume : Measure ℝ).withDensityᵥ leadingCauchyDensity).variation)
      rw [Measure.variation_withDensityᵥ (L1.integrable_coeFn leadingCauchyDensity)]
      simpa only [ofReal_norm] using
        isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn leadingCauchyDensity).norm.2
    exact Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hB)
  unfold leadingCauchyMeasure
  change (∫ᵛ x, f x ∂<•((1/2:ℝ) • A + D)) = _
  rw [VectorMeasure.integral_add_vectorMeasure (hA.smul_vectorMeasure _) hD,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  change (1/2:ℝ) * (∫ᵛ x, f x ∂<•(Measure.dirac (0:ℝ)).toSignedMeasure) +
    (∫ᵛ x, f x ∂<•((volume : Measure ℝ).withDensityᵥ leadingCauchyDensity)) = _
  rw [VectorMeasure.integral_toSignedMeasure, integral_dirac f 0,
    signed_density_integral _ f (L1.integrable_coeFn leadingCauchyDensity) hf K hB]

/-- The cosine transform of the actual signed leading measure. -/
theorem leading_cauchy_measure_cosine_readout (u : ℝ) :
    (∫ᵛ r, Real.cos (r*u) ∂<•leadingCauchyMeasure) =
      (1/2 : ℝ) + cauchyCosinePairing u leadingCauchyDensity := by
  have hm : Measurable (fun r : ℝ => Real.cos (r*u)) := by fun_prop
  rw [leading_cauchy_measure_integral _ hm 1 (fun r => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one (r*u))]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rfl

end WP.V5.Spectral.LeadingMeasure
