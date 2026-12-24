import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialGridDensityCoordinates
import Mathlib.MeasureTheory.Group.Prod

/-! Physical height and minimum coordinates of an ordinary closed scalar bridge,
changed to the positive excursion coordinates on the branch where the last gap wins. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- All signed heights after the initial height zero, and all physical gap minima
including the gap that closes the bridge. -/
abbrev OrdinaryBridgeClosedGrid (n : ℕ) := (Fin n → ℝ) × (Fin (n + 1) → ℝ)

/-- The actual cyclic bridge heights, with the designated initial height zero. -/
def ordinaryBridgeClosedHeights (n : ℕ) (p : OrdinaryBridgeClosedGrid n) :
    Fin (n + 1) → ℝ := Fin.cons 0 p.1

/-- On this signed branch the original minimum is in the last physical gap. -/
def ordinaryBridgeTerminalWinner (n : ℕ) : Set (OrdinaryBridgeClosedGrid n) :=
  {p | p.2 (Fin.last n) < min (ordinaryBridgeClosedHeights n p (Fin.last n)) 0 ∧
    ∀ i : Fin n, p.2 (Fin.last n) < p.2 i.castSucc ∧
      p.2 i.castSucc <
        min (ordinaryBridgeClosedHeights n p i.castSucc) (ordinaryBridgeClosedHeights n p i.succ)}

/-- Subtract the true minimum in the terminal gap from every height and interior minimum. -/
def shiftOrdinaryTerminalMinimum (n : ℕ) (p : OrdinaryBridgeClosedGrid n) :
    RadialGridData n :=
  let m := p.2 (Fin.last n)
  (-m, (fun i => p.1 i - m), fun i => p.2 i.castSucc - m)

/-- Recover the signed ordinary coordinates in the branch with a terminal winner. -/
def unshiftOrdinaryTerminalMinimum (n : ℕ) (q : RadialGridData n) :
    OrdinaryBridgeClosedGrid n :=
  ((fun i => q.2.1 i - q.1), Fin.snoc (fun i => q.2.2 i - q.1) (-q.1))

theorem unshift_shiftOrdinaryTerminalMinimum (n : ℕ) (p : OrdinaryBridgeClosedGrid n) :
    unshiftOrdinaryTerminalMinimum n (shiftOrdinaryTerminalMinimum n p) = p := by
  apply Prod.ext
  · funext i
    dsimp [shiftOrdinaryTerminalMinimum, unshiftOrdinaryTerminalMinimum]
    ring
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [unshiftOrdinaryTerminalMinimum, shiftOrdinaryTerminalMinimum]
    · simp only [unshiftOrdinaryTerminalMinimum, shiftOrdinaryTerminalMinimum, Fin.snoc_castSucc]
      ring

theorem shift_unshiftOrdinaryTerminalMinimum (n : ℕ) (q : RadialGridData n) :
    shiftOrdinaryTerminalMinimum n (unshiftOrdinaryTerminalMinimum n q) = q := by
  apply Prod.ext
  · simp [shiftOrdinaryTerminalMinimum, unshiftOrdinaryTerminalMinimum]
  · apply Prod.ext <;> funext i <;>
      simp [shiftOrdinaryTerminalMinimum, unshiftOrdinaryTerminalMinimum]

private theorem ordinaryBridgeClosed_gridTranslation (n : ℕ) (v : ℝ) :
    MeasurePreserving (fun f : Fin n → ℝ => fun i => f i - v) := by
  refine volume_preserving_pi (f := fun _ : Fin n => fun x : ℝ => x - v) ?_
  intro _
  have h : MeasurePreserving (fun x : ℝ => -v + x) :=
    ⟨continuous_const.add continuous_id |>.measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) (-v)⟩
  simpa only [sub_eq_add_neg, add_comm] using h

/-- The complete change of coordinates has unit Jacobian on product Lebesgue measure. -/
theorem measurePreserving_shiftOrdinaryTerminalMinimum (n : ℕ) :
    MeasurePreserving (shiftOrdinaryTerminalMinimum n) := by
  let V := Fin n → ℝ
  let split : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × V :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hSplit : MeasurePreserving split := volume_preserving_piFinSuccAbove _ _
  have hRight := (MeasurePreserving.id (volume : Measure V)).prod hSplit
  let assoc : (V × ℝ) × V ≃ᵐ V × ℝ × V := MeasurableEquiv.prodAssoc
  let reassoc : (ℝ × V) × V ≃ᵐ ℝ × V × V := MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving assoc := volume_preserving_prodAssoc
  have hReassoc : MeasurePreserving reassoc := volume_preserving_prodAssoc
  have hSwap : MeasurePreserving (@Prod.swap V ℝ) := Measure.measurePreserving_swap
  have hBlocks := hReassoc.comp ((hSwap.prod (MeasurePreserving.id (volume : Measure V))).comp
    (hAssoc.symm assoc))
  have hFirst := hBlocks.comp hRight
  have hShear : MeasurePreserving (fun p : ℝ × V × V =>
      (p.1, (fun i => p.2.1 i - p.1), fun i => p.2.2 i - p.1)) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (μc := (volume : Measure (V × V))) (μd := (volume : Measure (V × V)))
      (g := fun (a : ℝ) (p : V × V) => ((fun i => p.1 i - a), fun i => p.2 i - a)) ?_ ?_
    · exact (measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_snd.fst).sub
        measurable_fst).prodMk
        (measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_snd.snd).sub
          measurable_fst)
    · exact ae_of_all _ fun a =>
        ((ordinaryBridgeClosed_gridTranslation n a).prod
          (ordinaryBridgeClosed_gridTranslation n a)).map_eq
  have hNeg : MeasurePreserving (fun x : ℝ => -x) := by
    refine ⟨continuous_neg.measurable, ?_⟩
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
      using Real.map_volume_mul_left (a := -1) (by norm_num)
  have h := (hNeg.prod (MeasurePreserving.id (volume : Measure (V × V)))).comp
    (hShear.comp hFirst)
  convert h using 1
  funext p
  change shiftOrdinaryTerminalMinimum n p =
    (-(p.2 (Fin.last n)), (fun i => p.1 i - p.2 (Fin.last n)),
      fun i => p.2 ((Fin.last n).succAbove i) - p.2 (Fin.last n))
  rw [shiftOrdinaryTerminalMinimum]
  congr 2
  funext i
  rw [Fin.succAbove_last]

private theorem shiftOrdinaryTerminalMinimum_height (n : ℕ) (p : OrdinaryBridgeClosedGrid n)
    (i : Fin (n + 1)) :
    radialGridHeights n (shiftOrdinaryTerminalMinimum n p) i =
      ordinaryBridgeClosedHeights n p i - p.2 (Fin.last n) := by
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [radialGridHeights, shiftOrdinaryTerminalMinimum, ordinaryBridgeClosedHeights]

/-- The branch with a strict terminal winner maps exactly onto the genuine radial grid support. -/
theorem shiftOrdinaryTerminalMinimum_mem_support_iff (n : ℕ) (p : OrdinaryBridgeClosedGrid n) :
    shiftOrdinaryTerminalMinimum n p ∈ radialGridDensitySupport n ↔
      p ∈ ordinaryBridgeTerminalWinner n := by
  change (0 < -p.2 (Fin.last n) ∧ ∀ i : Fin n, p.2 i.castSucc - p.2 (Fin.last n) ∈
      Ioo 0 (min (radialGridHeights n (shiftOrdinaryTerminalMinimum n p) i.castSucc)
        (radialGridHeights n (shiftOrdinaryTerminalMinimum n p) i.succ))) ↔ _
  simp only [shiftOrdinaryTerminalMinimum_height, Set.mem_Ioo, lt_min_iff, sub_pos,
    sub_lt_sub_iff_right, ordinaryBridgeTerminalWinner, mem_ofPred_eq]
  constructor
  · rintro ⟨hZero, hp⟩
    refine ⟨⟨?_, neg_pos.mp hZero⟩, hp⟩
    cases n with
    | zero => simpa [ordinaryBridgeClosedHeights] using neg_pos.mp hZero
    | succ n =>
      have h := hp (Fin.last n)
      rw [Fin.succ_last] at h
      linarith [h.1, h.2.2]
  · rintro ⟨⟨_, hZero⟩, hp⟩
    exact ⟨neg_pos.mpr hZero, hp⟩

theorem measurableSet_ordinaryBridgeTerminalWinner (n : ℕ) :
    MeasurableSet (ordinaryBridgeTerminalWinner n) := by
  have h : ordinaryBridgeTerminalWinner n =
      shiftOrdinaryTerminalMinimum n ⁻¹' radialGridDensitySupport n := by
    ext p
    exact (shiftOrdinaryTerminalMinimum_mem_support_iff n p).symm
  rw [h]
  exact (measurePreserving_shiftOrdinaryTerminalMinimum n).measurable
    (measurableSet_radialGridDensitySupport n)

/-- Signed physical gap lengths, in cycle order and including the closing gap. -/
def ordinaryBridgeClosedGridGapSum (n : ℕ) (p : OrdinaryBridgeClosedGrid n) : ℝ :=
  (∑ i : Fin n, (ordinaryBridgeClosedHeights n p i.castSucc +
    ordinaryBridgeClosedHeights n p i.succ - 2 * p.2 i.castSucc)) +
    (ordinaryBridgeClosedHeights n p (Fin.last n) - 2 * p.2 (Fin.last n))

/-- The complete positive excursion gap length, including its two boundary gaps. -/
def radialClosedGridGapSum (n : ℕ) (q : RadialGridData n) : ℝ :=
  q.1 + (∑ i : Fin n, (radialGridHeights n q i.castSucc + radialGridHeights n q i.succ -
    2 * q.2.2 i)) + radialGridHeights n q (Fin.last n)

/-- Splitting the winning gap at the true minimum preserves the entire physical gap length. -/
theorem radialClosedGridGapSum_shiftOrdinaryTerminalMinimum (n : ℕ)
    (p : OrdinaryBridgeClosedGrid n) :
    radialClosedGridGapSum n (shiftOrdinaryTerminalMinimum n p) =
      ordinaryBridgeClosedGridGapSum n p := by
  have hGap (i : Fin n) :
      radialGridHeights n (shiftOrdinaryTerminalMinimum n p) i.castSucc +
        radialGridHeights n (shiftOrdinaryTerminalMinimum n p) i.succ -
        2 * (shiftOrdinaryTerminalMinimum n p).2.2 i =
      ordinaryBridgeClosedHeights n p i.castSucc + ordinaryBridgeClosedHeights n p i.succ -
        2 * p.2 i.castSucc := by
    rw [shiftOrdinaryTerminalMinimum_height, shiftOrdinaryTerminalMinimum_height]
    dsimp [shiftOrdinaryTerminalMinimum]
    ring
  unfold radialClosedGridGapSum ordinaryBridgeClosedGridGapSum
  simp_rw [hGap, shiftOrdinaryTerminalMinimum_height]
  dsimp [shiftOrdinaryTerminalMinimum]
  ring

end WP.V5.Brownian.MeasuredReroot
