import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialFiniteGridLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourGridAnchorRotation

/-! The product of Lebesgue coordinates for the original finite radial
grid is preserved when appending a gap, and its height factors telescope. -/

noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev V (n : ℕ) := Fin n → ℝ

private def exchangeRadialGridFactors (n : ℕ) (p : (V n × V n) × (ℝ × ℝ)) :
    (V n × ℝ) × (V n × ℝ) :=
  ((p.1.1, p.2.1), p.1.2, p.2.2)

private theorem measurePreserving_exchangeRadialGridFactors (n : ℕ) :
    MeasurePreserving (exchangeRadialGridFactors n) := by
  let e₁ : ((V n × V n) × (ℝ × ℝ)) ≃ᵐ V n × V n × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  let e₂ : ((V n × ℝ) × ℝ) ≃ᵐ V n × ℝ × ℝ := MeasurableEquiv.prodAssoc
  let e₃ : ((ℝ × V n) × ℝ) ≃ᵐ ℝ × V n × ℝ := MeasurableEquiv.prodAssoc
  let e₄ : ((V n × ℝ) × (V n × ℝ)) ≃ᵐ V n × ℝ × (V n × ℝ) := MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving e₁ := volume_preserving_prodAssoc
  have h₂ : MeasurePreserving e₂ := volume_preserving_prodAssoc
  have h₃ : MeasurePreserving e₃ := volume_preserving_prodAssoc
  have h₄ : MeasurePreserving e₄ := volume_preserving_prodAssoc
  have hSwap : MeasurePreserving (@Prod.swap (V n) ℝ) := Measure.measurePreserving_swap
  have hMiddle := (MeasurePreserving.id (volume : Measure (V n))).prod
    (h₃.comp ((hSwap.prod (MeasurePreserving.id (volume : Measure ℝ))).comp (h₂.symm e₂)))
  exact (h₄.symm e₄).comp (hMiddle.comp h₁)

/-- The literal addition of a new height and gap minimum is a
Lebesgue-preserving reassembly of the reference product coordinates. -/
theorem measurePreserving_appendRadialGridGap (n : ℕ) :
    MeasurePreserving (appendRadialGridGap n) := by
  let e : (RadialGridData n × (ℝ × ℝ)) ≃ᵐ ℝ × (V n × V n) × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving e := volume_preserving_prodAssoc
  have hSwap : MeasurePreserving (@Prod.swap (V n) ℝ) := Measure.measurePreserving_swap
  have hSnoc := (measurePreserving_snoc n).comp hSwap
  have hInner := (hSnoc.prod hSnoc).comp (measurePreserving_exchangeRadialGridFactors n)
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hInner).comp hAssoc

/-- List the observed heights in their physical order. -/
def radialGridHeights (n : ℕ) (p : RadialGridData n) : V (n + 1) :=
  Fin.cons p.1 p.2.1

/-- The strict support of the radial entrance and all the adjoining
physical gap minima. -/
def radialGridDensitySupport (n : ℕ) : Set (RadialGridData n) :=
  {p | 0 < p.1 ∧ ∀ i : Fin n, p.2.2 i ∈ Ioo 0
    (min (radialGridHeights n p i.castSucc) (radialGridHeights n p i.succ))}

private theorem measurable_radialGridHeights (n : ℕ) (i : Fin (n + 1)) :
    Measurable (fun p : RadialGridData n => radialGridHeights n p i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd.fst

theorem measurableSet_radialGridDensitySupport (n : ℕ) :
    MeasurableSet (radialGridDensitySupport n) := by
  have h : radialGridDensitySupport n = {p : RadialGridData n | 0 < p.1} ∩
      ⋂ i : Fin n, {p : RadialGridData n | p.2.2 i ∈ Ioo 0
        (min (radialGridHeights n p i.castSucc) (radialGridHeights n p i.succ))} := by
    ext p
    simp only [radialGridDensitySupport, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  rw [h]
  apply (measurableSet_lt measurable_const measurable_fst).inter
  apply MeasurableSet.iInter
  intro i
  have hM : Measurable (fun p : RadialGridData n => p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  exact (measurableSet_lt measurable_const hM).inter
    (measurableSet_lt hM ((measurable_radialGridHeights n i.castSucc).min
      (measurable_radialGridHeights n i.succ)))

private theorem radialGridHeights_last (n : ℕ) (p : RadialGridData n) :
    radialGridHeights n p (Fin.last n) = lastRadialGridHeight n p := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [radialGridHeights, ← Fin.succ_last, Fin.cons_succ]
    rfl

private theorem radialGridHeights_append (n : ℕ) (p : RadialGridData n × (ℝ × ℝ))
    (i : Fin (n + 1)) :
    radialGridHeights (n + 1) (appendRadialGridGap n p) i.castSucc =
      radialGridHeights n p.1 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have hCast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    rw [hCast]
    simp only [radialGridHeights, appendRadialGridGap, Fin.cons_succ, Fin.snoc_castSucc]

private theorem radialGridHeights_append_last (n : ℕ) (p : RadialGridData n × (ℝ × ℝ)) :
    radialGridHeights (n + 1) (appendRadialGridGap n p) (Fin.last (n + 1)) = p.2.1 := by
  rw [radialGridHeights, ← Fin.succ_last, Fin.cons_succ]
  change @Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.1 p.2.1 (Fin.last n) = p.2.1
  rw [Fin.snoc_last]

private theorem radialGridGap_castSucc (n : ℕ) (p : RadialGridData n × (ℝ × ℝ)) (i : Fin n) :
    (appendRadialGridGap n p).2.2 i.castSucc ∈
      Ioo 0 (min (radialGridHeights (n + 1) (appendRadialGridGap n p) i.castSucc.castSucc)
        (radialGridHeights (n + 1) (appendRadialGridGap n p) i.castSucc.succ)) ↔
      p.1.2.2 i ∈ Ioo 0
        (min (radialGridHeights n p.1 i.castSucc) (radialGridHeights n p.1 i.succ)) := by
  have hCast : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [hCast, radialGridHeights_append, radialGridHeights_append]
  change (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.2 p.2.2 i.castSucc) ∈
    Ioo 0 (min (radialGridHeights n p.1 i.castSucc) (radialGridHeights n p.1 i.succ)) ↔ _
  rw [Fin.snoc_castSucc]

private theorem radialGridGap_last (n : ℕ) (p : RadialGridData n × (ℝ × ℝ)) :
    (appendRadialGridGap n p).2.2 (Fin.last n) ∈
      Ioo 0 (min (radialGridHeights (n + 1) (appendRadialGridGap n p) (Fin.last n).castSucc)
        (radialGridHeights (n + 1) (appendRadialGridGap n p) (Fin.last n).succ)) ↔
      p.2.2 ∈ Ioo 0 (min (lastRadialGridHeight n p.1) p.2.1) := by
  rw [radialGridHeights_append, radialGridHeights_last, Fin.succ_last,
    radialGridHeights_append_last]
  change (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.2 p.2.2 (Fin.last n)) ∈
    Ioo 0 (min (lastRadialGridHeight n p.1) p.2.1) ↔ _
  rw [Fin.snoc_last]

/-- Appending a gap imposes exactly its physical constraints on
the new endpoint and minimum, with all the previous constraints retained. -/
theorem appendRadialGridGap_support_iff (n : ℕ) (p : RadialGridData n × (ℝ × ℝ)) :
    appendRadialGridGap n p ∈ radialGridDensitySupport (n + 1) ↔
      p.1 ∈ radialGridDensitySupport n ∧ 0 < p.2.1 ∧
        p.2.2 ∈ Ioo 0 (min (lastRadialGridHeight n p.1) p.2.1) := by
  constructor
  · intro h
    have hLast := (radialGridGap_last n p).mp (h.2 (Fin.last n))
    refine ⟨⟨h.1, fun i => (radialGridGap_castSucc n p i).mp (h.2 i.castSucc)⟩, ?_, hLast⟩
    exact hLast.1.trans (hLast.2.trans_le (min_le_right _ _))
  · rintro ⟨hOld, _, hLast⟩
    exact ⟨hOld.1, fun i => Fin.lastCases ((radialGridGap_last n p).mpr hLast)
      (fun j => (radialGridGap_castSucc n p j).mpr (hOld.2 j)) i⟩

theorem lastRadialGridHeight_pos_of_mem_support (n : ℕ) (p : RadialGridData n)
    (hp : p ∈ radialGridDensitySupport n) : 0 < lastRadialGridHeight n p := by
  cases n with
  | zero => exact hp.1
  | succ n =>
    have h := hp.2 (Fin.last n)
    have hPos := h.1.trans (h.2.trans_le (min_le_right _ _))
    change 0 < radialGridHeights (n + 1) p (Fin.last n).succ at hPos
    rw [Fin.succ_last, radialGridHeights_last] at hPos
    exact hPos

/-- The gap distance between two successive observed heights. -/
def radialGridInteriorDistances (n : ℕ) (p : RadialGridData n) (i : Fin n) : ℝ :=
  radialGridHeights n p i.castSucc + radialGridHeights n p i.succ - 2 * p.2.2 i

private theorem radialGridInteriorDistances_append_castSucc (n : ℕ)
    (p : RadialGridData n × (ℝ × ℝ)) (i : Fin n) :
    radialGridInteriorDistances (n + 1) (appendRadialGridGap n p) i.castSucc =
      radialGridInteriorDistances n p.1 i := by
  unfold radialGridInteriorDistances
  have hCast : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [hCast, radialGridHeights_append, radialGridHeights_append]
  change radialGridHeights n p.1 i.castSucc + radialGridHeights n p.1 i.succ -
    2 * (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.2 p.2.2 i.castSucc) = _
  rw [Fin.snoc_castSucc]

private theorem radialGridInteriorDistances_append_last (n : ℕ)
    (p : RadialGridData n × (ℝ × ℝ)) :
    radialGridInteriorDistances (n + 1) (appendRadialGridGap n p) (Fin.last n) =
      lastRadialGridHeight n p.1 + p.2.1 - 2 * p.2.2 := by
  unfold radialGridInteriorDistances
  rw [radialGridHeights_append, radialGridHeights_last, Fin.succ_last,
    radialGridHeights_append_last]
  change lastRadialGridHeight n p.1 + p.2.1 -
    2 * (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.2 p.2.2 (Fin.last n)) = _
  rw [Fin.snoc_last]

/-- On an unpinned radial grid, the original entrance and all physical
gaps contribute one density each, with a single terminal height factor. -/
def radialUnpinnedGridWeight (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0)
    (p : RadialGridData n) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity a p.1) *
    (∏ i : Fin n, ENNReal.ofReal (contourGapDensity (Δ i) (radialGridInteriorDistances n p i))) *
    ENNReal.ofReal (lastRadialGridHeight n p)

theorem measurable_contourGapWeightFactor (t : ℝ≥0) :
    Measurable (fun x => ENNReal.ofReal (contourGapDensity t x)) := by
  unfold contourGapDensity gaussianPDFReal
  fun_prop

theorem measurable_radialGridGapProduct (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    Measurable (fun p : RadialGridData n => ENNReal.ofReal (contourGapDensity a p.1) *
      ∏ i : Fin n, ENNReal.ofReal (contourGapDensity (Δ i) (radialGridInteriorDistances n p i))) := by
  have hDist (i : Fin n) : Measurable (radialGridInteriorDistances n · i) := by
    unfold radialGridInteriorDistances
    have hHeights := (measurable_radialGridHeights n i.castSucc).add
      (measurable_radialGridHeights n i.succ)
    exact hHeights.sub (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd.snd))
  exact ((measurable_contourGapWeightFactor a).comp measurable_fst).mul
    (Finset.measurable_prod _ fun i _ => (measurable_contourGapWeightFactor (Δ i)).comp (hDist i))

theorem measurable_radialUnpinnedGridWeight (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    Measurable (radialUnpinnedGridWeight a n Δ) :=
  (measurable_radialGridGapProduct a n Δ).mul (measurable_lastRadialGridHeight n).ennreal_ofReal

/-- The radial factor for a new gap exactly replaces the earlier
terminal height by the new one. -/
theorem radialUnpinnedGridWeight_append (a : ℝ≥0) (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : RadialGridData n × (ℝ × ℝ)) (hp : 0 < lastRadialGridHeight n p.1) :
    radialUnpinnedGridWeight a (n + 1) Δ (appendRadialGridGap n p) =
      radialUnpinnedGridWeight a n (fun i => Δ i.castSucc) p.1 *
        ENNReal.ofReal (p.2.1 / lastRadialGridHeight n p.1) *
        ENNReal.ofReal (contourGapDensity (Δ (Fin.last n))
          (lastRadialGridHeight n p.1 + p.2.1 - 2 * p.2.2)) := by
  let x := lastRadialGridHeight n p.1
  let y := p.2.1
  let A (i : Fin (n + 1)) := ENNReal.ofReal
    (contourGapDensity (Δ i) (radialGridInteriorDistances (n + 1) (appendRadialGridGap n p) i))
  let B (i : Fin n) := ENNReal.ofReal
    (contourGapDensity (Δ i.castSucc) (radialGridInteriorDistances n p.1 i))
  let Q := ENNReal.ofReal (contourGapDensity (Δ (Fin.last n)) (x + y - 2 * p.2.2))
  have hRatio : ENNReal.ofReal x * ENNReal.ofReal (y / x) = ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_mul hp.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hA (i : Fin n) : A i.castSucc = B i := by
    unfold A B
    rw [radialGridInteriorDistances_append_castSucc]
  have hLast : A (Fin.last n) = Q := by
    unfold A Q
    rw [radialGridInteriorDistances_append_last]
  have hEnd : lastRadialGridHeight (n + 1) (appendRadialGridGap n p) = y := by
    rw [← radialGridHeights_last, radialGridHeights_append_last]
  change ENNReal.ofReal (contourGapDensity a p.1.1) * (∏ i, A i) *
      ENNReal.ofReal (lastRadialGridHeight (n + 1) (appendRadialGridGap n p)) =
    ENNReal.ofReal (contourGapDensity a p.1.1) * (∏ i, B i) *
      ENNReal.ofReal x * ENNReal.ofReal (y / x) * Q
  rw [Fin.prod_univ_castSucc, hLast, hEnd, ← hRatio]
  have hProd : (∏ i : Fin n, A i.castSucc) = ∏ i : Fin n, B i :=
    Finset.prod_congr rfl fun i _ => hA i
  rw [hProd]
  ac_rfl

end WP.V5.Brownian.MeasuredReroot
