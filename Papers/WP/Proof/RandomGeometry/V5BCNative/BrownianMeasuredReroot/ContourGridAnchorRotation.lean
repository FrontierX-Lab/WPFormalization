import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourRunningMinimum

/-! The full height and minimum coordinate change when rerooting one
step along an arbitrarily long finite ordered contour grid. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

private abbrev V (n : ℕ) := Fin n → ℝ

/-- One first interior height, the remaining heights, and the minima
of all gaps between consecutive interior anchors. -/
abbrev ContourGridAnchorData (n : ℕ) := ℝ × (V (n + 1) × V (n + 1))

private def splitFirst (n : ℕ) (x : V (n + 1)) : ℝ × V n :=
  (x 0, fun i => x i.succ)

private theorem measurePreserving_splitFirst (n : ℕ) : MeasurePreserving (splitFirst n) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0

theorem measurePreserving_snoc (n : ℕ) :
    MeasurePreserving (fun p : ℝ × V n => (Fin.snoc p.2 p.1 : V (n + 1))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  convert h.symm e using 1
  funext p
  change Fin.snoc p.2 p.1 = @Fin.insertNth n (fun _ : Fin (n + 1) => ℝ) (Fin.last n) p.1 p.2
  rw [Fin.insertNth_last']

private def reflectContourGridMinima (n : ℕ) (m : V (n + 1)) : V (n + 1) :=
  let q := rotateContourMinimumGrid n (splitFirst n m)
  Fin.snoc q.2 q.1

private theorem measurePreserving_reflectContourGridMinima (n : ℕ) :
    MeasurePreserving (reflectContourGridMinima n) :=
  (measurePreserving_snoc n).comp
    ((measurePreserving_rotateContourMinimumGrid n).comp (measurePreserving_splitFirst n))

private theorem continuous_contourRunningMinimum (n : ℕ) (i : Fin (n + 1)) :
    Continuous fun p : ℝ × V n => contourRunningMinimum n p i := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous fun p : ℝ × V (n + 1) => p.1
      exact continuous_fst
    · have hMap : Continuous (fun p : ℝ × V (n + 1) =>
          (min p.1 (p.2 0), fun i : Fin n => p.2 i.succ)) :=
        (continuous_fst.min ((continuous_apply _).comp continuous_snd)).prodMk
          (continuous_pi fun i : Fin n => (continuous_apply i.succ).comp continuous_snd)
      change Continuous (fun p : ℝ × V (n + 1) =>
        @Fin.cons (n + 1) (fun _ : Fin (n + 2) => ℝ) p.1
          (contourRunningMinimum n (min p.1 (p.2 0), fun i => p.2 i.succ)) j.succ)
      simp only [Fin.cons_succ]
      exact (ih j).comp hMap

private def rotateAnchorHeights (n : ℕ) (p : ℝ × V (n + 1)) : ℝ × V (n + 1) :=
  (p.2 0, Fin.snoc (fun i => p.2 i.succ) p.1)

private theorem measurePreserving_rotateAnchorHeights (n : ℕ) :
    MeasurePreserving (rotateAnchorHeights n) := by
  let e : ((ℝ × ℝ) × V n) ≃ᵐ ℝ × ℝ × V n := MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving e := volume_preserving_prodAssoc
  have hSplit := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_splitFirst n)
  have hSwap : MeasurePreserving (@Prod.swap ℝ ℝ) := Measure.measurePreserving_swap
  have hLast := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_snoc n)
  have hSwapFirst := hSwap.prod (MeasurePreserving.id (volume : Measure (V n)))
  have h := hLast.comp (hAssoc.comp (hSwapFirst.comp ((hAssoc.symm e).comp hSplit)))
  exact h

private theorem measurePreserving_vectorTranslation {n : ℕ} (v : V n) :
    MeasurePreserving (fun x : V n => v + x) := by
  exact volume_preserving_pi fun i =>
    ⟨continuous_const.add continuous_id |>.measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) (v i)⟩

private theorem measurePreserving_vectorNegation (n : ℕ) :
    MeasurePreserving (fun v : V n => -v) := by
  refine volume_preserving_pi (f := fun _ : Fin n => fun x : ℝ => -x) ?_
  intro _
  refine ⟨continuous_neg.measurable, ?_⟩
  simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
    using Real.map_volume_mul_left (a := -1) (by norm_num)

private theorem measurePreserving_vectorShear {A : Type*} [MeasureSpace A]
    [SigmaFinite (volume : Measure A)] {n : ℕ} (f : A → V n) (hf : Measurable f) :
    MeasurePreserving (fun p : A × V n => (p.1, f p.1 + p.2)) :=
  (MeasurePreserving.id (volume : Measure A)).skew_product
    ((hf.comp measurable_fst).add measurable_snd)
    (ae_of_all _ fun a => (measurePreserving_vectorTranslation (f a)).map_eq)

private def shiftAnchorHeights (n : ℕ) (p : ℝ × V (n + 1)) : V (n + 1) :=
  fun i => p.1 - 2 * contourRunningMinimum n (splitFirst n p.2) i

private theorem measurable_shiftAnchorHeights (n : ℕ) : Measurable (shiftAnchorHeights n) := by
  have hf := (measurePreserving_splitFirst n).measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ × V (n + 1) → V (n + 1)))
  exact measurable_pi_iff.mpr fun i => measurable_fst.sub
    (measurable_const.mul ((continuous_contourRunningMinimum n i).measurable.comp hf))

/-- Reroot at the first interior anchor, shifting and rotating the
heights and reflecting the literal minimum coordinates. -/
def rotateContourGridAnchors (n : ℕ) (p : ContourGridAnchorData n) : ContourGridAnchorData n :=
  let y := shiftAnchorHeights n (p.1, p.2.2) + p.2.1
  let q := rotateAnchorHeights n (p.1, y)
  let m := reflectContourGridMinima n p.2.2
  (q.1, q.2, fun i => p.1 - m i)

/-- The complete finite grid coordinate transport has unit Jacobian
with respect to the Lebesgue measure of every height and minimum. -/
theorem measurePreserving_rotateContourGridAnchors (n : ℕ) :
    MeasurePreserving (rotateContourGridAnchors n) := by
  let W := V (n + 1)
  let e : ((ℝ × W) × W) ≃ᵐ ℝ × W × W := MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving e := volume_preserving_prodAssoc
  have hInv := hAssoc.symm e
  have hSwap : MeasurePreserving (fun p : ℝ × W × W => (p.1, p.2.swap)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap
  have hShift := measurePreserving_vectorShear (shiftAnchorHeights n)
    (measurable_shiftAnchorHeights n)
  have hReflect := (MeasurePreserving.id (volume : Measure (ℝ × W))).prod
    (measurePreserving_reflectContourGridMinima n)
  have hNeg := (MeasurePreserving.id (volume : Measure (ℝ × W))).prod
    (measurePreserving_vectorNegation (n + 1))
  have hTranslate := measurePreserving_vectorShear
    (fun p : ℝ × W => fun _ : Fin (n + 1) => p.1)
    (measurable_pi_iff.mpr fun _ => measurable_fst)
  have hRotate := (measurePreserving_rotateAnchorHeights n).prod
    (MeasurePreserving.id (volume : Measure W))
  have hA := hInv.comp (hSwap.comp (hAssoc.comp (hShift.comp (hInv.comp hSwap))))
  have hB := hTranslate.comp (hNeg.comp (hReflect.comp hA))
  have hAll := hAssoc.comp (hRotate.comp hB)
  convert hAll using 1
  funext p
  simp only [rotateContourGridAnchors, Function.comp_apply, Prod.map, id_eq,
    rotateAnchorHeights, sub_eq_add_neg]
  rfl

/-- Read the running minimum from an original list of gap minima. -/
def contourGridRunningMinimum (n : ℕ) (p : ContourGridAnchorData n) : V (n + 1) :=
  contourRunningMinimum n (splitFirst n p.2.2)

/-- Read the ordered anchor heights from the original recorded data. -/
def contourGridHeights (n : ℕ) (p : ContourGridAnchorData n) : V (n + 2) :=
  Fin.cons p.1 p.2.1

/-- Every original anchor other than the old root representative gives
the same rerooted height as the running-minimum formula. -/
theorem rotateContourGridAnchors_height (n : ℕ) (p : ContourGridAnchorData n)
    (i : Fin (n + 1)) :
    contourGridHeights n (rotateContourGridAnchors n p) i.castSucc =
      p.1 + p.2.1 i - 2 * contourGridRunningMinimum n p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (p.1 - 2 * contourGridRunningMinimum n p 0) + p.2.1 0 = _
    ring
  · have hCast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    rw [hCast]
    simp only [contourGridHeights, rotateContourGridAnchors, rotateAnchorHeights, Fin.cons_succ,
      Fin.snoc_castSucc, Pi.add_apply, shiftAnchorHeights, contourGridRunningMinimum]
    ring

/-- The final rotated height is the original starting anchor height. -/
theorem rotateContourGridAnchors_height_last (n : ℕ) (p : ContourGridAnchorData n) :
    contourGridHeights n (rotateContourGridAnchors n p) (Fin.last (n + 1)) = p.1 := by
  rw [← Fin.succ_last]
  simp only [contourGridHeights, rotateContourGridAnchors, rotateAnchorHeights,
    Fin.cons_succ, Fin.snoc_last]

/-- The two neighboring running minima determine every transported
interior gap minimum in the exact original coordinates. -/
theorem rotateContourGridAnchors_minimum (n : ℕ) (p : ContourGridAnchorData n) (i : Fin n) :
    (rotateContourGridAnchors n p).2.2 i.castSucc =
      p.1 - (contourGridRunningMinimum n p i.castSucc + contourGridRunningMinimum n p i.succ -
        p.2.2 i.succ) := by
  change p.1 - reflectContourGridMinima n p.2.2 i.castSucc = _
  unfold reflectContourGridMinima contourGridRunningMinimum
  rw [Fin.snoc_castSucc, rotateContourMinimumGrid_reflected]
  rfl

/-- The gap between the final two rotated anchors uses the final
running minimum of the original grid. -/
theorem rotateContourGridAnchors_minimum_last (n : ℕ) (p : ContourGridAnchorData n) :
    (rotateContourGridAnchors n p).2.2 (Fin.last n) =
      p.1 - contourGridRunningMinimum n p (Fin.last n) := by
  change p.1 - reflectContourGridMinima n p.2.2 (Fin.last n) = _
  unfold reflectContourGridMinima contourGridRunningMinimum
  rw [Fin.snoc_last, rotateContourMinimumGrid_final]

/-- The original distance at each interior gap of the contour grid. -/
def contourGridInteriorGapDistances (n : ℕ) (p : ContourGridAnchorData n) : V (n + 1) :=
  fun i => contourGridHeights n p i.castSucc + contourGridHeights n p i.succ - 2 * p.2.2 i

/-- The first rotated height is the former distance across the first
interior gap. -/
theorem rotateContourGridAnchors_first_gap (n : ℕ) (p : ContourGridAnchorData n) :
    (rotateContourGridAnchors n p).1 = contourGridInteriorGapDistances n p 0 := by
  change contourGridHeights n (rotateContourGridAnchors n p) ((0 : Fin (n + 1)).castSucc) = _
  rw [rotateContourGridAnchors_height]
  simp only [contourGridRunningMinimum, contourRunningMinimum_zero, splitFirst]
  rfl

/-- Rotated interior gap distances are exactly the next original
interior distances. The new last interior gap is the old terminal gap. -/
theorem rotateContourGridAnchors_interior_gap (n : ℕ) (p : ContourGridAnchorData n)
    (i : Fin n) :
    contourGridInteriorGapDistances n (rotateContourGridAnchors n p) i.castSucc =
      contourGridInteriorGapDistances n p i.succ := by
  unfold contourGridInteriorGapDistances
  have hCast : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [hCast, rotateContourGridAnchors_height, rotateContourGridAnchors_height,
    rotateContourGridAnchors_minimum]
  simp only [contourGridHeights, Fin.cons_succ]
  -- The unrotated first endpoint is the preceding original interior height.
  have hCast' : i.succ.castSucc = i.castSucc.succ := hCast.symm
  rw [hCast', Fin.cons_succ]
  ring

theorem rotateContourGridAnchors_last_interior_gap (n : ℕ) (p : ContourGridAnchorData n) :
    contourGridInteriorGapDistances n (rotateContourGridAnchors n p) (Fin.last n) =
      p.2.1 (Fin.last n) := by
  unfold contourGridInteriorGapDistances
  rw [Fin.succ_last, rotateContourGridAnchors_height, rotateContourGridAnchors_height_last,
    rotateContourGridAnchors_minimum_last]
  ring

end WP.V5.Brownian.MeasuredReroot
