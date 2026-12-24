import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourWrappedAnchor
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialGaussian

/-! One-time rerooting marginals at every elapsed time of the original
normalized radial bridge, including the two seam representatives. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private theorem intervalLabelCost_root_zero_right (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (v : I) :
    intervalLabelCost e 0 v = e v := by
  have hBounds : BddBelow ((e : ℝ → ℝ) '' Icc 0 (v : ℝ)) :=
    (isCompact_Icc.image e.continuous).bddBelow
  have hZero : (0 : ℝ) ∈ (e : ℝ → ℝ) '' Icc 0 (v : ℝ) :=
    ⟨0, ⟨le_rfl, v.property.1⟩, he.1⟩
  have hFloor : sInf ((e : ℝ → ℝ) '' Icc 0 (v : ℝ)) = 0 := by
    refine le_antisymm (csInf_le hBounds hZero) (le_csInf ⟨0, hZero⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact he.2.2 x ⟨hx.1, hx.2.trans v.property.2⟩
  change e 0 + e v - 2 * sInf ((e : ℝ → ℝ) '' uIcc 0 (v : ℝ)) = _
  rw [uIcc_of_le v.property.1, hFloor, he.1, mul_zero, zero_add, sub_zero]

private theorem intervalLabelCost_root_one_right (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (v : I) :
    intervalLabelCost e v 1 = e v := by
  have hBounds : BddBelow ((e : ℝ → ℝ) '' Icc (v : ℝ) 1) :=
    (isCompact_Icc.image e.continuous).bddBelow
  have hZero : (0 : ℝ) ∈ (e : ℝ → ℝ) '' Icc (v : ℝ) 1 :=
    ⟨1, ⟨v.property.2, le_rfl⟩, he.2.1⟩
  have hFloor : sInf ((e : ℝ → ℝ) '' Icc (v : ℝ) 1) = 0 := by
    refine le_antisymm (csInf_le hBounds hZero) (le_csInf ⟨0, hZero⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact he.2.2 x ⟨v.property.1.trans hx.1, hx.2⟩
  change e v + e 1 - 2 * sInf ((e : ℝ → ℝ) '' uIcc (v : ℝ) 1) = _
  rw [uIcc_of_le v.property.2, hFloor, he.2.1, mul_zero, add_zero, sub_zero]

private theorem ae_normalized_rootedUnitContourLifetimes :
    ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure, e ∈ rootedUnitContourLifetimes := by
  filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
    ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
  exact ⟨he.1, he.2, hNon.1⟩

/-- Each evaluation of the actual recoded normalized radial lifetime
has the original marginal at the same elapsed time. -/
theorem normalizedExcursionRadialBridgeLaw_recode_eval (r v : I) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e => recodeUnitContourLifetime r e v) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e => e (v : ℝ)) := by
  by_cases hv0 : v = 0
  · subst v
    apply Measure.map_congr
    filter_upwards [ae_normalized_rootedUnitContourLifetimes] with e he
    rw [recodeUnitContourLifetime_apply_mem r 0 e he]
    change rerootedUnitContourLifetime r e 0 = e 0
    rw [he.1]
    exact (rerootedUnitContourLifetime_rooted e he.1 he.2.1 he.2.2 r).2.1
  by_cases hv1 : v = 1
  · subst v
    apply Measure.map_congr
    filter_upwards [ae_normalized_rootedUnitContourLifetimes] with e he
    rw [recodeUnitContourLifetime_apply_mem r 1 e he]
    change rerootedUnitContourLifetime r e 1 = e 1
    rw [he.2.1]
    exact (rerootedUnitContourLifetime_rooted e he.1 he.2.1 he.2.2 r).2.2.1
  have hvPos : 0 < (v : ℝ) :=
    lt_of_le_of_ne v.property.1 fun h => hv0 (Subtype.ext h.symm)
  have hvLt : (v : ℝ) < 1 :=
    lt_of_le_of_ne v.property.2 fun h => hv1 (Subtype.ext h)
  by_cases hr0 : (r : ℝ) = 0
  · apply Measure.map_congr
    filter_upwards [ae_normalized_rootedUnitContourLifetimes] with e he
    rw [recodeUnitContourLifetime_apply_mem r v e he]
    change rotatedUnitContourLabels r (intervalLabelCost e r) v = _
    rw [rotatedUnitContourLabels_apply, hr0, zero_add, ite_eq_left v.property.2]
    exact intervalLabelCost_root_zero_right e he v
  by_cases hr1 : (r : ℝ) = 1
  · apply Measure.map_congr
    filter_upwards [ae_normalized_rootedUnitContourLifetimes] with e he
    rw [recodeUnitContourLifetime_apply_mem r v e he]
    change rotatedUnitContourLabels r (intervalLabelCost e r) v = _
    rw [rotatedUnitContourLabels_apply, hr1, ite_eq_right (show ¬ 1 + (v : ℝ) ≤ 1 by
      linarith only [hvPos])]
    rw [add_comm (1 : ℝ) (v : ℝ), add_sub_cancel_right]
    have hSymm : intervalLabelCost e 1 v = intervalLabelCost e v 1 := by
      unfold intervalLabelCost
      rw [uIcc_comm, add_comm (e 1) (e v)]
    rw [hSymm]
    exact intervalLabelCost_root_one_right e he v
  have hrPos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm hr0)
  have hrLt : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 hr1
  rcases lt_trichotomy ((r : ℝ) + v) 1 with h | h | h
  · exact normalizedExcursionRadialBridgeLaw_recode_eval_of_add_lt_one r v hrPos hvPos h
  · have ht : (v : ℝ) = 1 - (r : ℝ) := by linarith only [h]
    have hSymm := normalizedExcursionRadialBridgeLaw_eval_reverse (r : ℝ) r.property
    rw [← ht] at hSymm
    refine Eq.trans ?_ hSymm
    apply Measure.map_congr
    filter_upwards [ae_normalized_rootedUnitContourLifetimes] with e he
    rw [recodeUnitContourLifetime_apply_mem r v e he]
    change rotatedUnitContourLabels r (intervalLabelCost e r) v = _
    rw [rotatedUnitContourLabels_apply, h, ite_eq_left le_rfl]
    exact intervalLabelCost_root_one_right e he r
  · exact normalizedExcursionRadialBridgeLaw_recode_eval_of_one_lt_add r v hrLt hvLt h

end WP.V5.Brownian.MeasuredReroot
