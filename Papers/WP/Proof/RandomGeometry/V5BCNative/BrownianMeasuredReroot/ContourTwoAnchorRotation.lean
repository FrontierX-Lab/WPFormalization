import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourMinimumRotationJacobian
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity

/-! Rotate the two interior anchors of a three-gap contour. The new
variables are the two rooted heights and the physical minimum between
them, in cyclic order starting at the original first interior anchor. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The two new heights and their gap minimum in the rotated contour. -/
def rotateContourTwoAnchors (p : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (p.1 + p.2.1 - 2 * p.2.2, p.1, p.1 - p.2.2)

private theorem measurePreserving_negReal : MeasurePreserving (fun x : ℝ => -x) := by
  refine ⟨continuous_neg.measurable, ?_⟩
  simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
    using Real.map_volume_mul_left (a := -1) (by norm_num)

private theorem measurePreserving_groupedShear (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => (p.1, f p.1 + p.2)) :=
  (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
    ((hf.comp measurable_fst).add measurable_snd)
    (ae_of_all _ fun p =>
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) (f p))

/-- The full two-anchor change of real variables has unit Lebesgue
Jacobian. The original minimum is reflected before shifting a height. -/
theorem measurePreserving_rotateContourTwoAnchors :
    MeasurePreserving rotateContourTwoAnchors := by
  let e : ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving e := volume_preserving_prodAssoc
  have hInv := hAssoc.symm e
  have hSwapLast : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.swap)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap
  have hNeg := (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod measurePreserving_negReal
  have hFirst := measurePreserving_groupedShear Prod.fst measurable_fst
  have hSecond := measurePreserving_groupedShear (fun p => -p.1 + 2 * p.2) (by fun_prop)
  have hSwap : MeasurePreserving (@Prod.swap (ℝ × ℝ) ℝ) := Measure.measurePreserving_swap
  have hA := hFirst.comp (hNeg.comp hInv)
  have hB := hInv.comp (hSwapLast.comp (hAssoc.comp hA))
  have hAll := hSwap.comp (hSecond.comp hB)
  convert hAll using 1
  funext p
  apply Prod.ext
  · change p.1 + p.2.1 - 2 * p.2.2 = (-p.1 + 2 * (p.1 + -p.2.2)) + p.2.1
    ring
  · change (p.1, p.1 - p.2.2) = (p.1, p.1 + -p.2.2)
    rw [sub_eq_add_neg]

/-- The open support of the densities of two positive heights and their
strictly interior minimum. -/
def contourTwoAnchorsSupport : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1}

theorem measurableSet_contourTwoAnchorsSupport : MeasurableSet contourTwoAnchorsSupport :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter
        (measurableSet_lt measurable_snd.snd (measurable_fst.min measurable_snd.fst))))

private theorem rotateContourTwoAnchors_mem_support {p : ℝ × (ℝ × ℝ)}
    (hp : p ∈ contourTwoAnchorsSupport) : rotateContourTwoAnchors p ∈ contourTwoAnchorsSupport := by
  rcases hp with ⟨hx, _, hm, hSmall⟩
  have hx' : p.2.2 < p.1 := hSmall.trans_le (min_le_left _ _)
  have hy' : p.2.2 < p.2.1 := hSmall.trans_le (min_le_right _ _)
  change 0 < p.1 + p.2.1 - 2 * p.2.2 ∧ 0 < p.1 ∧ 0 < p.1 - p.2.2 ∧
    p.1 - p.2.2 < min (p.1 + p.2.1 - 2 * p.2.2) p.1
  exact ⟨by linarith only [hx', hy'], hx, sub_pos.mpr hx',
    lt_min (by linarith only [hy']) (by linarith only [hm])⟩

private theorem rotateContourTwoAnchors_three (p : ℝ × (ℝ × ℝ)) :
    rotateContourTwoAnchors (rotateContourTwoAnchors (rotateContourTwoAnchors p)) = p := by
  unfold rotateContourTwoAnchors
  apply Prod.ext
  · dsimp
    ring
  · apply Prod.ext <;> dsimp <;> ring

/-- The support is preserved in both directions at the original rotation. -/
theorem rotateContourTwoAnchors_mem_support_iff (p : ℝ × (ℝ × ℝ)) :
    rotateContourTwoAnchors p ∈ contourTwoAnchorsSupport ↔ p ∈ contourTwoAnchorsSupport := by
  constructor
  · intro h
    have h' := rotateContourTwoAnchors_mem_support (rotateContourTwoAnchors_mem_support h)
    exact rotateContourTwoAnchors_three p ▸ h'
  · exact rotateContourTwoAnchors_mem_support

/-- The three successive gap weights of the original two-anchor density. -/
def contourTwoAnchorsGapWeight (s t u : ℝ≥0) (p : ℝ × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity s p.1) *
    ENNReal.ofReal (contourGapDensity t (p.1 + p.2.1 - 2 * p.2.2)) *
    ENNReal.ofReal (contourGapDensity u p.2.1)

/-- The corresponding cyclic change of durations preserves the exact
density weight before terminal normalization. -/
theorem contourTwoAnchorsGapWeight_rotate (s t u : ℝ≥0) (p : ℝ × (ℝ × ℝ)) :
    contourTwoAnchorsGapWeight t u s (rotateContourTwoAnchors p) =
      contourTwoAnchorsGapWeight s t u p := by
  unfold contourTwoAnchorsGapWeight rotateContourTwoAnchors
  dsimp
  have h : (p.1 + p.2.1 - 2 * p.2.2) + p.1 - 2 * (p.1 - p.2.2) = p.2.1 := by ring
  rw [h]
  ac_rfl

end WP.V5.Brownian.MeasuredReroot
