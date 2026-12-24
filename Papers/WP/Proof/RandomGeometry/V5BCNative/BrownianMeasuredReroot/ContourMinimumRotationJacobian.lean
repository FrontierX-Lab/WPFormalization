import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change of two adjacent minimum coordinates when a contour is
rerooted at its first interior anchor. It preserves planar Lebesgue
measure on the original real-valued minimum coordinates. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- Given a running minimum and the next gap minimum, record the updated
running minimum and the reflected minimum for the rerooted gap. -/
def rotateContourMinimumPair (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := min p.1 p.2
  (m, p.1 + m - p.2)

private def reflectMinimumPair (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.1 + p.1 - p.2)

private theorem rotateContourMinimumPair_of_le (p : ℝ × ℝ) (h : p.1 ≤ p.2) :
    rotateContourMinimumPair p = reflectMinimumPair p := by
  rw [rotateContourMinimumPair, min_eq_left h]
  rfl

private theorem rotateContourMinimumPair_of_ge (p : ℝ × ℝ) (h : p.2 ≤ p.1) :
    rotateContourMinimumPair p = p.swap := by
  rw [rotateContourMinimumPair, min_eq_right h]
  change (p.2, p.1 + p.2 - p.2) = (p.2, p.1)
  rw [add_sub_cancel_right]

/-- The original running and gap minima can be read from the two
rotated coordinates by the explicit inverse. -/
theorem rotateContourMinimumPair_inverse (p : ℝ × ℝ) :
    let q := rotateContourMinimumPair p
    let b := max q.1 q.2
    (b, b + q.1 - q.2) = p := by
  rcases le_total p.1 p.2 with h | h
  · simp only [rotateContourMinimumPair_of_le p h, reflectMinimumPair]
    rw [max_eq_left (show p.1 + p.1 - p.2 ≤ p.1 by linarith only [h])]
    exact Prod.ext rfl (by ring)
  · simp only [rotateContourMinimumPair_of_ge p h, Prod.fst_swap, Prod.snd_swap]
    rw [max_eq_right h]
    exact Prod.ext rfl (by ring)

/-- Lebesgue measure in both real minimum coordinates is preserved by
the piecewise-linear contour change. -/
theorem measurePreserving_rotateContourMinimumPair :
    MeasurePreserving rotateContourMinimumPair ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let L : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hLm : MeasurableSet L := measurableSet_le measurable_snd measurable_fst
  have hM : Measurable rotateContourMinimumPair := by
    unfold rotateContourMinimumPair
    fun_prop
  have hNegReal : MeasurePreserving (fun x : ℝ => -x) := by
    refine ⟨continuous_neg.measurable, ?_⟩
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
      using Real.map_volume_mul_left (a := -1) (by norm_num)
  have hNeg : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) μ μ :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod hNegReal
  have hShear : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) μ μ :=
    measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have hReflect : MeasurePreserving reflectMinimumPair μ μ := by
    convert hShear.comp (hShear.comp hNeg) using 1
    funext p
    exact Prod.ext rfl (by simp only [Function.comp_apply, reflectMinimumPair]; ring)
  have hSwap : MeasurePreserving (@Prod.swap ℝ ℝ) μ μ := Measure.measurePreserving_swap
  refine ⟨hM, ?_⟩
  ext U hU
  rw [Measure.map_apply hM hU]
  have hr (p : ℝ × ℝ) : reflectMinimumPair p ∈ L ↔ p.1 ≤ p.2 := by
    change p.1 + p.1 - p.2 ≤ p.1 ↔ p.1 ≤ p.2
    constructor <;> intro h <;> linarith only [h]
  have hs (p : ℝ × ℝ) : p.swap ∈ L ↔ p.1 ≤ p.2 := Iff.rfl
  have hPre : rotateContourMinimumPair ⁻¹' U =
      (reflectMinimumPair ⁻¹' (U ∩ L)) ∪ (Prod.swap ⁻¹' (U ∩ Lᶜ)) := by
    ext p
    by_cases h : p.1 ≤ p.2
    · rw [mem_preimage, rotateContourMinimumPair_of_le p h]
      simp only [mem_union, mem_preimage, mem_inter_iff, mem_compl_iff, hr, hs, h,
        and_true, not_true_eq_false, and_false, or_false]
    · rw [mem_preimage, rotateContourMinimumPair_of_ge p (le_of_not_ge h)]
      simp only [mem_union, mem_preimage, mem_inter_iff, mem_compl_iff, hr, hs, h,
        and_false, false_or, not_false_eq_true, and_true]
  have hDisjoint :
      Disjoint (reflectMinimumPair ⁻¹' (U ∩ L)) (Prod.swap ⁻¹' (U ∩ Lᶜ)) := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    exact (hs p).not.mp hq.2 ((hr p).mp hp.2)
  have hTargetDisjoint : Disjoint (U ∩ L) (U ∩ Lᶜ) :=
    Set.disjoint_left.mpr fun p hp hq => hq.2 hp.2
  rw [hPre, measure_union hDisjoint (hSwap.measurable (hU.inter hLm.compl))]
  rw [← Measure.map_apply hReflect.measurable (hU.inter hLm), hReflect.map_eq,
    ← Measure.map_apply hSwap.measurable (hU.inter hLm.compl), hSwap.map_eq,
    ← measure_union hTargetDisjoint (hU.inter hLm.compl), ← inter_union_distrib_left,
    union_compl_self, inter_univ]

end WP.V5.Brownian.MeasuredReroot
