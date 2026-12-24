import Papers.WP.Proof.External.Classical.ActualMeasuredChernAtlas

/-! The local chart formula gives integrability by compact support. -/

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

omit [Fintype ι] in
theorem chartDensity_measurable (i : ι) : Measurable (chartDensity w r i) := by
  classical
  let ev := ContinuousAlternatingMap.apply ℝ (RealChartPoint d) ℝ
    (Pi.basisFun ℝ (Fin d))
  have hc : ContinuousOn (chartDensity w r i) (C.chart i) :=
    (ev.continuous.comp_continuousOn (w.property.1 i).continuousOn).div_const _
  have he : (C.chart i).piecewise (chartDensity w r i) (fun _ => 0) =
      chartDensity w r i := by
    funext x
    by_cases hx : x ∈ C.chart i
    · exact Set.piecewise_eq_of_mem _ _ _ hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, chartDensity, w.property.2.1 i x hx]
      simp
  exact he ▸ hc.measurable_piecewise continuousOn_const (C.chartOpen i).measurableSet

omit [Fintype ι] in
theorem integrable_chartDensity_cutoff (i : ι) :
    Integrable (fun x => P.weight i x * chartDensity w r i x)
      (volume.restrict (C.chart i)) := by
  have hi := integrable_chartCutoff_coefficient (μ := volume) (C.chartOpen i)
    (P.smooth i) (P.compact i) (P.subordinate i) (w.property.1 i) (Pi.basisFun ℝ (Fin d))
  refine (hi.div_const r).integrableOn.congr ?_
  filter_upwards with x
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, chartDensity, mul_div_assoc]

omit [Fintype ι] in
theorem integrable_quotient_cutoff [∀ i, Nonempty (G i)] (i : ι)
    (U : Set Q) (π : RealChartPoint d → Q) (φ : Q → ℝ)
    (hπ : Measurable π) (hφ : Measurable φ) (hs : ∀ x ∉ U, φ x = 0)
    (hp : ∀ᵐ x ∂volume.restrict (C.chart i), φ (π x) = P.weight i x)
    (hn : ∀ᵐ x ∂volume.restrict (C.chart i), 0 ≤ chartDensity w r i x)
    (hm : ν.restrict U = (Fintype.card (G i) : ℝ≥0∞)⁻¹ •
      ((volume.restrict (C.chart i)).withDensity
        (fun x => ENNReal.ofReal (chartDensity w r i x))).map π) :
    Integrable φ ν := by
  have hsu : Function.support φ ⊆ U := fun x hx => by
    by_contra he
    exact hx (hs x he)
  rw [← integrableOn_iff_integrable_of_support_subset hsu, IntegrableOn, hm]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr ?_)
  · rw [integrable_map_measure hφ.aestronglyMeasurable hπ.aemeasurable]
    apply (integrable_withDensity_iff_integrable_smul
      (chartDensity_measurable w r i).real_toNNReal).mpr
    refine (P.integrable_chartDensity_cutoff w r i).congr ?_
    filter_upwards [hp, hn] with x hx hnx
    rw [Function.comp_apply, hx, NNReal.smul_def, Real.coe_toNNReal _ hnx,
      smul_eq_mul, mul_comm]
  · exact_mod_cast Fintype.card_ne_zero

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
