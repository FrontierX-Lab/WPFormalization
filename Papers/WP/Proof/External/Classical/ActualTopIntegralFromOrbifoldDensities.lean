import Papers.WP.Proof.AlgebraicGeometry.ActualOrbifoldChernPairing
import Papers.WP.Proof.External.Classical.ActualMassFromLocalDensities

/-! A local equality of measures on each chart suffices to compute
the total mass by the top pairing. Multiplicities are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

open Set MeasureTheory
open scoped ENNReal

variable {Q ι A : Type} [MeasurableSpace Q] [Fintype ι] {d : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint d)}
    (P : OpenAtlasIntegralCutoff C) (G : ι → Type) [∀ i, Fintype (G i)]
    (ν : Measure Q) (w : C.forms d) (r : ℝ)

/-- The local density uses the alternating form on the actual coordinate basis. -/
def chartDensity (i : ι) (x : RealChartPoint d) : ℝ :=
  w.val i x (Pi.basisFun ℝ (Fin d)) / r

/-- Local comparison with the same quotient measure and chart cutoffs.
The data are only tested on the coordinate domains, allowing null boundaries. -/
def LocalVolumeComparison : Prop :=
  ∃ (U : ι → Set Q) (π : ι → RealChartPoint d → Q) (φ : ι → Q → ℝ),
    (∀ i, Measurable (π i)) ∧ (∀ i, Measurable (φ i)) ∧
    (∀ i, Integrable (φ i) ν) ∧ (∀ i q, q ∉ U i → φ i q = 0) ∧
    (∀ᵐ q ∂ν, ∑ i, φ i q = 1) ∧
    (∀ i, ∀ᵐ x ∂volume.restrict (C.chart i), φ i (π i x) = P.weight i x) ∧
    (∀ i, Measurable (chartDensity w r i)) ∧
    (∀ i, ∀ᵐ x ∂volume.restrict (C.chart i), 0 ≤ chartDensity w r i x) ∧
    ∀ i, ν.restrict (U i) = (Fintype.card (G i) : ℝ≥0∞)⁻¹ •
      ((volume.restrict (C.chart i)).withDensity
        (fun x => ENNReal.ofReal (chartDensity w r i x))).map (π i)

theorem localVolumeComparison_mass [IsFiniteMeasure ν] (h : P.LocalVolumeComparison G ν w r) :
    (ν univ).toReal = P.topIntegral G w / r := by
  obtain ⟨U, π, φ, hπ, hφ, hi, hs, hsum, hp, hd, hn, hm⟩ := h
  rw [WP.External.TopPairing.mass_from_local_densities ν
    (fun i => volume.restrict (C.chart i)) U π φ (chartDensity w r)
    (fun i => Fintype.card (G i)) hπ hφ hd hn hs hm hsum hi]
  change _ = (∑ i, finiteQuotientTopIntegral (G i) (C.chart i)
    (realChartWeight (P.weight i) (w.val i))) / r
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold finiteQuotientTopIntegral realChartTopIntegral
  rw [mul_div_assoc, ← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp i] with x hx
  rw [hx, chartDensity, realChartWeight]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
