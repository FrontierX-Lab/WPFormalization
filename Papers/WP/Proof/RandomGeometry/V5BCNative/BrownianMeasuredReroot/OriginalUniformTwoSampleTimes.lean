import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Sorting two actual independent unit uniform sample times. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev U := Ioo (0 : ℝ) 1
private abbrev ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- First sampled time and duration to the second, after ordering the two sample times. -/
def orderedUniformTimeDurations (p : ℝ × ℝ) : ℝ × ℝ :=
  (min p.1 p.2, max p.1 p.2 - min p.1 p.2)

/-- Positive first and second widths of two ordered times in the unit interval. -/
def orderedUniformPositiveGaps : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (1 - p.1)}

theorem measurableSet_orderedUniformPositiveGaps : MeasurableSet orderedUniformPositiveGaps :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)))

private def strictlyOrderedTimes : Set (ℝ × ℝ) :=
  (U ×ˢ U) ∩ {p | p.1 < p.2}

private theorem measurableSet_strictlyOrderedTimes : MeasurableSet strictlyOrderedTimes :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd)

private def timeShear (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - p.1)

private theorem timeShear_preimage :
    timeShear ⁻¹' orderedUniformPositiveGaps = strictlyOrderedTimes := by
  ext p
  change (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 - p.1 ∈ Ioo 0 (1 - p.1)) ↔
    (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1) ∧ p.1 < p.2
  constructor
  · rintro ⟨ha, hb, hc⟩
    have hlt : p.1 < p.2 := sub_pos.mp hb
    refine ⟨⟨ha, ha.1.trans hlt, ?_⟩, hlt⟩
    linarith
  · rintro ⟨⟨ha, hb⟩, hlt⟩
    refine ⟨ha, sub_pos.mpr hlt, ?_⟩
    linarith only [hb.2]

private theorem timeDiagonal_null : ν {p | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (r : ℝ) : (volume : Measure ℝ) (Prod.mk r ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    rw [show Prod.mk r ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {r} by
      ext x
      change r = x ↔ x = r
      exact eq_comm, measure_singleton]
  simp_rw [h]
  exact lintegral_zero

/-- Sorting two independent uniform times and converting to successive durations gives
twice Lebesgue measure on the actual positive two-gap domain. -/
theorem original_orderedUniformTimeDurations_lintegral (F : ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ p, F (orderedUniformTimeDurations p)
      ∂((volume : Measure ℝ).restrict U).prod ((volume : Measure ℝ).restrict U)) =
      2 * ∫⁻ p in orderedUniformPositiveGaps, F p ∂ν := by
  let A := strictlyOrderedTimes
  let B := Prod.swap ⁻¹' A
  let J : Set (ℝ × ℝ) := U ×ˢ U
  let Δ : Set (ℝ × ℝ) := {p | p.1 = p.2}
  let G := F ∘ orderedUniformTimeDurations
  have hA : MeasurableSet A := measurableSet_strictlyOrderedTimes
  have hB : MeasurableSet B := hA.preimage measurable_swap
  have hG : Measurable G := hF.comp (by unfold orderedUniformTimeDurations; fun_prop)
  have hDisj : Disjoint A B :=
    Set.disjoint_left.mpr fun p hp hq =>
      (show p.1 < p.2 from hp.2).not_gt (show p.2 < p.1 from hq.2)
  have hSubsetA : A ⊆ J := inter_subset_left
  have hSubsetB : B ⊆ J := fun p h => ⟨h.1.2, h.1.1⟩
  have hAB : A ∪ B = J ∩ Δᶜ := by
    ext p
    constructor
    · rintro (h | h)
      · exact ⟨hSubsetA h, h.2.ne⟩
      · exact ⟨hSubsetB h, h.2.ne'⟩
    · intro h
      rcases lt_or_gt_of_ne h.2 with hlt | hgt
      · exact Or.inl ⟨h.1, hlt⟩
      · exact Or.inr ⟨⟨h.1.2, h.1.1⟩, hgt⟩
  have hAED : ∀ᵐ p ∂ν, p ∉ Δ := ae_iff.2 (by
    rw [show {p | ¬ p ∉ Δ} = Δ by ext p; simp]
    exact timeDiagonal_null)
  have hAeAB : J =ᵐ[ν] A ∪ B := by
    filter_upwards [hAED] with p hp
    rw [hAB]
    exact propext ⟨fun h => ⟨h, hp⟩, And.left⟩
  have hSymm : (∫⁻ p in B, G p ∂ν) = ∫⁻ p in A, G p ∂ν := by
    have hs : MeasurePreserving Prod.swap ν ν := Measure.measurePreserving_swap
    have h := hs.setLIntegral_comp_preimage hA hG
    change (∫⁻ p in B, G p.swap ∂ν) = _ at h
    have hGswap (p : ℝ × ℝ) : G p.swap = G p := by
      unfold G orderedUniformTimeDurations
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, min_comm p.2 p.1,
        max_comm p.2 p.1]
    simp_rw [hGswap] at h
    exact h
  have hOrdered : (∫⁻ p in A, G p ∂ν) = ∫⁻ p in orderedUniformPositiveGaps, F p ∂ν := by
    have hShear : MeasurePreserving timeShear ν ν := by
      convert (measurePreserving_prod_neg_add (volume : Measure ℝ) volume) using 1
      funext p
      exact Prod.ext rfl (by simp [timeShear, sub_eq_add_neg, add_comm])
    have h := hShear.setLIntegral_comp_preimage measurableSet_orderedUniformPositiveGaps hF
    rw [timeShear_preimage] at h
    refine Eq.trans ?_ h
    apply setLIntegral_congr_fun hA
    intro p hp
    change F (min p.1 p.2, max p.1 p.2 - min p.1 p.2) = F (p.1, p.2 - p.1)
    rw [min_eq_left hp.2.le, max_eq_right hp.2.le]
  change (∫⁻ p, G p ∂((volume : Measure ℝ).restrict U).prod ((volume : Measure ℝ).restrict U)) = _
  rw [Measure.prod_restrict, Measure.restrict_congr_set hAeAB,
    lintegral_union hB hDisj, hSymm, hOrdered, two_mul]

end WP.V5.Brownian.MeasuredReroot
