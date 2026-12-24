import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory
open scoped UpperHalfPlane

/-- A fixed measurable part of a compact chart needs no spatially continuous
indicator. Compact domination gives actual integral continuity in the
parameter, so finite disjoint chart refinements can be used directly. -/
theorem compact_measurable_integral_continuous
    {J : Set ℝ} {K A : Set ℍ} (hJ : IsCompact J) (hK : IsCompact K)
    (hA : MeasurableSet A) (hAK : A ⊆ K) {G : ℝ → ℍ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (J ×ˢ K)) :
    ContinuousOn (fun s => ∫ z in A, G s z) J := by
  obtain ⟨M,hM⟩ := (hJ.prod hK).bddAbove_image hG.norm
  apply continuousOn_of_dominated (μ := volume.restrict A) (bound := fun _ => M)
  · intro s hs
    have hc : ContinuousOn (G s) K :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨hs,hz⟩)
    exact hc.aestronglyMeasurable_of_subset_isCompact hK hA hAK
  · intro s hs
    filter_upwards [ae_restrict_mem hA] with z hz
    exact hM ⟨(s,z),⟨hs,hAK hz⟩,rfl⟩
  · exact integrableOn_const ((measure_mono hAK).trans_lt hK.measure_lt_top).ne
  · filter_upwards [ae_restrict_mem hA] with z hz
    exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs,hAK hz⟩)

end WP.V5.Stage1.MovingArea
