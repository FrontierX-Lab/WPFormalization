import Papers.WP.Proof.External.Classical.ActualIntegrableChartDensities

/-! Compact cutoff supports force finiteness without a global mass bound. -/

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

/-- Local comparison with the same quotient measure and chart cutoffs.
The data are only tested on the coordinate domains, allowing null boundaries. -/
def QuotientChartDensity : Prop :=
  ∃ (U : ι → Set Q) (π : ι → RealChartPoint d → Q) (φ : ι → Q → ℝ),
    (∀ i, Measurable (π i)) ∧ (∀ i, Measurable (φ i)) ∧
    (∀ i q, q ∉ U i → φ i q = 0) ∧
    (∀ᵐ q ∂ν, ∑ i, φ i q = 1) ∧
    (∀ i, ∀ᵐ x ∂volume.restrict (C.chart i), φ i (π i x) = P.weight i x) ∧
    (∀ i, ∀ᵐ x ∂volume.restrict (C.chart i), 0 ≤ chartDensity w r i x) ∧
    ∀ i, ν.restrict (U i) = (Fintype.card (G i) : ℝ≥0∞)⁻¹ •
      ((volume.restrict (C.chart i)).withDensity
        (fun x => ENNReal.ofReal (chartDensity w r i x))).map (π i)

theorem finite_and_localComparison [∀ i, Nonempty (G i)]
    (h : P.QuotientChartDensity G ν w r) :
    IsFiniteMeasure ν ∧ P.LocalVolumeComparison G ν w r := by
  obtain ⟨U, π, φ, hπ, hφ, hs, hsum, hp, hn, hm⟩ := h
  have hi (i : ι) : Integrable (φ i) ν :=
    P.integrable_quotient_cutoff G ν w r i (U i) (π i) (φ i)
      (hπ i) (hφ i) (hs i) (hp i) (hn i) (hm i)
  have h1 : Integrable (fun _ : Q => (1 : ℝ)) ν :=
    (integrable_finsetSum Finset.univ (f := φ) fun i _ => hi i).congr hsum
  exact ⟨(integrable_const_iff.mp h1).resolve_left one_ne_zero,
    U, π, φ, hπ, hφ, hi, hs, hsum, hp, chartDensity_measurable w r, hn, hm⟩

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
