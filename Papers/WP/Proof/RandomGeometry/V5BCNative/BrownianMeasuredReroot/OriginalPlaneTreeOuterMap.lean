import Mathlib

/-! Exact transport of arbitrary outer events under continuous projections
of a probability coupling on a Polish space. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

theorem outer_map_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (ν : Measure A) [IsProbabilityMeasure ν] [ν.InnerRegular]
    {f : A → B} (hf : Continuous f) (S : Set B) : ν.map f S = ν (f ⁻¹' S) := by
  refine le_antisymm ?_ (Measure.le_map_apply hf.measurable.aemeasurable S)
  have : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let T := toMeasurable ν (f ⁻¹' S)
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have h : ν Tᶜ ≤ 1 - ν.map f S := by
    rw [hT.compl.measure_eq_iSup_isCompact ν]
    refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
    have ha : S ⊆ (f '' K)ᶜ := by
      rintro _ hy ⟨x, hx, rfl⟩
      exact hK hx (subset_toMeasurable ν (f ⁻¹' S) hy)
    have hb := tsub_le_tsub_left (measure_mono (μ := ν.map f) ha) 1
    rw [measure_compl (hc.image hf).measurableSet (measure_ne_top _ _), measure_univ,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hb
    exact (Measure.le_map_apply_image hf.measurable.aemeasurable K).trans hb
  have h' := tsub_le_tsub_left h 1
  rwa [measure_compl hT (measure_ne_top _ _), measure_univ,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
    show ν T = ν (f ⁻¹' S) from measure_toMeasurable _] at h'

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
