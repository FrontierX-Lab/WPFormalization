import Papers.WP.Proof.External.Classical.ActualMarkedMeasuresOnCommonQuotient

/-! Recover a finite mass from local quotient densities and a partition.
Neither the integral of the density nor the total mass is prescribed. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open Set MeasureTheory
open scoped ENNReal

variable {X Q ι : Type} [MeasurableSpace X] [MeasurableSpace Q]

/-- A weighted test on one quotient chart counts the entire isotropy. -/
theorem local_density_integral (ν : Measure Q) (μ : Measure X) (U : Set Q)
    (π : X → Q) (φ : Q → ℝ) (d : X → ℝ) (m : ℕ)
    (hπ : Measurable π) (hφ : Measurable φ) (hd : Measurable d)
    (hn : ∀ᵐ x ∂μ, 0 ≤ d x) (hs : ∀ x ∉ U, φ x = 0)
    (hν : ν.restrict U = (m : ℝ≥0∞)⁻¹ •
      (μ.withDensity (fun x => ENNReal.ofReal (d x))).map π) :
    (∫ q, φ q ∂ν) = (m : ℝ)⁻¹ * ∫ x, φ (π x) * d x ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, hν, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_map hπ.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-- The formulas are local equalities of measures on measurable patches.
The partition need only hold almost everywhere. -/
theorem mass_from_local_densities [Fintype ι] (ν : Measure Q) [IsFiniteMeasure ν]
    (μ : ι → Measure X) (U : ι → Set Q) (π : ι → X → Q)
    (φ : ι → Q → ℝ) (d : ι → X → ℝ) (m : ι → ℕ)
    (hπ : ∀ i, Measurable (π i)) (hφ : ∀ i, Measurable (φ i))
    (hd : ∀ i, Measurable (d i)) (hn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ d i x)
    (hs : ∀ i x, x ∉ U i → φ i x = 0)
    (hν : ∀ i, ν.restrict (U i) = (m i : ℝ≥0∞)⁻¹ •
      ((μ i).withDensity (fun x => ENNReal.ofReal (d i x))).map (π i))
    (hp : ∀ᵐ q ∂ν, ∑ i, φ i q = 1) (hi : ∀ i, Integrable (φ i) ν) :
    (ν univ).toReal = ∑ i, (m i : ℝ)⁻¹ * ∫ x, φ i (π i x) * d i x ∂μ i := by
  calc
    _ = ∫ _ : Q, (1 : ℝ) ∂ν := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
    _ = ∫ q, ∑ i, φ i q ∂ν := (integral_congr_ae hp).symm
    _ = ∑ i, ∫ q, φ i q ∂ν := integral_finsetSum _ fun i _ => hi i
    _ = _ := Finset.sum_congr rfl fun i _ =>
      local_density_integral ν (μ i) (U i) (π i) (φ i) (d i) (m i)
        (hπ i) (hφ i) (hd i) (hn i) (hs i) (hν i)

end WP.External.TopPairing
