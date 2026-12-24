import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeGridRootCoordinates

/-! Move the winning physical gap of an ordinary bridge to the boundary of the positive
excursion coordinates, by a joint rotation of all genuine heights and minima. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- For an anchor enumeration ending just before the winning gap, subtract the winning
minimum and read the original heights and surviving minima in the new order. -/
def rootOrdinaryBridgeGrid (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (p : OrdinaryBridgeClosedGrid n) : RadialGridData n :=
  let m := p.2 (σ (Fin.last n))
  let h := ordinaryBridgeClosedHeights n p
  (h (σ 0) - m, (fun i => h (σ i.succ) - m), fun i => p.2 (σ i.castSucc) - m)

private theorem measurePreserving_reorderGridHeights (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (fun q : RadialGridData n =>
      (radialGridHeights n q (σ 0),
        (fun i : Fin n => radialGridHeights n q (σ i.succ)), q.2.2)) := by
  let V := Fin n → ℝ
  let split : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × V :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let assoc : (ℝ × V) × V ≃ᵐ ℝ × V × V := MeasurableEquiv.prodAssoc
  have hSplit : MeasurePreserving split := volume_preserving_piFinSuccAbove _ _
  have hAssoc : MeasurePreserving assoc := volume_preserving_prodAssoc
  have hPerm (τ : Equiv.Perm (Fin (n + 1))) :
      MeasurePreserving (fun h : Fin (n + 1) → ℝ => fun i => h (τ i)) := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ) τ.symm using 1
    funext h i
    have he := MeasurableEquiv.piCongrLeft_apply_apply τ.symm (β := fun _ => ℝ) h (τ i)
    rw [Equiv.symm_apply_apply] at he
    exact he.symm
  have h := hAssoc.comp
    (((hSplit.comp ((hPerm σ).comp (hSplit.symm split))).prod
      (MeasurePreserving.id (volume : Measure V))).comp (hAssoc.symm assoc))
  convert h using 1
  funext q
  have hJoin : split.symm (q.1, q.2.1) = radialGridHeights n q := by
    change Fin.insertNth 0 q.1 q.2.1 = radialGridHeights n q
    rw [Fin.insertNth_zero', radialGridHeights]
  change _ = ((split (fun i => split.symm (q.1, q.2.1) (σ i))).1,
    (split (fun i => split.symm (q.1, q.2.1) (σ i))).2, q.2.2)
  rw [hJoin]
  rfl

/-- The rotation, winning-coordinate split, and translation are unit-Jacobian maps
on the full original real coordinates. -/
theorem measurePreserving_rootOrdinaryBridgeGrid (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (rootOrdinaryBridgeGrid n σ) := by
  have hPerm : MeasurePreserving (fun h : Fin (n + 1) → ℝ => fun i => h (σ i)) := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ.symm using 1
    funext h i
    have he := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ) h (σ i)
    rw [Equiv.symm_apply_apply] at he
    exact he.symm
  have h := (measurePreserving_reorderGridHeights n σ).comp
    ((measurePreserving_shiftOrdinaryTerminalMinimum n).comp
      ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod hPerm))
  convert h using 1
  funext p
  let q : OrdinaryBridgeClosedGrid n := (p.1, fun i => p.2 (σ i))
  change rootOrdinaryBridgeGrid n σ p =
    (radialGridHeights n (shiftOrdinaryTerminalMinimum n q) (σ 0),
      (fun i => radialGridHeights n (shiftOrdinaryTerminalMinimum n q) (σ i.succ)),
      fun i => p.2 (σ i.castSucc) - p.2 (σ (Fin.last n)))
  have h (i : Fin (n + 1)) : radialGridHeights n (shiftOrdinaryTerminalMinimum n q) i =
      ordinaryBridgeClosedHeights n p i - p.2 (σ (Fin.last n)) := by
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [q, radialGridHeights, shiftOrdinaryTerminalMinimum, ordinaryBridgeClosedHeights]
  simp only [rootOrdinaryBridgeGrid, h]

/-- Strict branch of the signed bridge observations with the indicated closing gap
the unique winner and all genuine minima below their two adjacent heights. -/
def ordinaryBridgeWinnerInOrder (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Set (OrdinaryBridgeClosedGrid n) :=
  {p | let h := ordinaryBridgeClosedHeights n p
       let m := p.2 (σ (Fin.last n))
       m < min (h (σ (Fin.last n))) (h (σ 0)) ∧
       ∀ i : Fin n, m < p.2 (σ i.castSucc) ∧
         p.2 (σ i.castSucc) < min (h (σ i.castSucc)) (h (σ i.succ))}

private theorem rootOrdinaryBridgeGrid_height (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (p : OrdinaryBridgeClosedGrid n) (i : Fin (n + 1)) :
    radialGridHeights n (rootOrdinaryBridgeGrid n σ p) i =
      ordinaryBridgeClosedHeights n p (σ i) - p.2 (σ (Fin.last n)) := by
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [rootOrdinaryBridgeGrid, radialGridHeights]

theorem rootOrdinaryBridgeGrid_mem_support_iff (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (p : OrdinaryBridgeClosedGrid n) :
    rootOrdinaryBridgeGrid n σ p ∈ radialGridDensitySupport n ↔
      p ∈ ordinaryBridgeWinnerInOrder n σ := by
  change (0 < ordinaryBridgeClosedHeights n p (σ 0) - p.2 (σ (Fin.last n)) ∧
      ∀ i : Fin n, p.2 (σ i.castSucc) - p.2 (σ (Fin.last n)) ∈
      Ioo 0 (min (radialGridHeights n (rootOrdinaryBridgeGrid n σ p) i.castSucc)
        (radialGridHeights n (rootOrdinaryBridgeGrid n σ p) i.succ))) ↔ _
  simp only [rootOrdinaryBridgeGrid_height, Set.mem_Ioo, lt_min_iff, sub_pos,
    sub_lt_sub_iff_right, ordinaryBridgeWinnerInOrder, mem_ofPred_eq]
  constructor
  · rintro ⟨hStart, hp⟩
    refine ⟨⟨?_, hStart⟩, hp⟩
    cases n with
    | zero => exact hStart
    | succ n =>
      have hi := hp (Fin.last n)
      rw [Fin.succ_last] at hi
      exact hi.1.trans hi.2.2
  · rintro ⟨⟨_, hStart⟩, hp⟩
    exact ⟨hStart, hp⟩

theorem measurableSet_ordinaryBridgeWinnerInOrder (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) : MeasurableSet (ordinaryBridgeWinnerInOrder n σ) := by
  have h : ordinaryBridgeWinnerInOrder n σ =
      rootOrdinaryBridgeGrid n σ ⁻¹' radialGridDensitySupport n := by
    ext p
    exact (rootOrdinaryBridgeGrid_mem_support_iff n σ p).symm
  rw [h]
  exact (measurePreserving_rootOrdinaryBridgeGrid n σ).measurable
    (measurableSet_radialGridDensitySupport n)

/-- Complete ordinary gap length in the chosen cyclic enumeration. -/
def ordinaryBridgeGapSumInOrder (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (p : OrdinaryBridgeClosedGrid n) : ℝ :=
  let h := ordinaryBridgeClosedHeights n p
  (∑ i : Fin n, (h (σ i.castSucc) + h (σ i.succ) - 2 * p.2 (σ i.castSucc))) +
    (h (σ (Fin.last n)) + h (σ 0) - 2 * p.2 (σ (Fin.last n)))

/-- With all gap lengths measured in the true contour coordinates, splitting the winning
gap does not change their sum. -/
theorem radialClosedGridGapSum_rootOrdinaryBridgeGrid (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (p : OrdinaryBridgeClosedGrid n) :
    radialClosedGridGapSum n (rootOrdinaryBridgeGrid n σ p) =
      ordinaryBridgeGapSumInOrder n σ p := by
  have hGap (i : Fin n) :
      radialGridHeights n (rootOrdinaryBridgeGrid n σ p) i.castSucc +
        radialGridHeights n (rootOrdinaryBridgeGrid n σ p) i.succ -
        2 * (rootOrdinaryBridgeGrid n σ p).2.2 i =
      ordinaryBridgeClosedHeights n p (σ i.castSucc) +
        ordinaryBridgeClosedHeights n p (σ i.succ) - 2 * p.2 (σ i.castSucc) := by
    rw [rootOrdinaryBridgeGrid_height, rootOrdinaryBridgeGrid_height]
    dsimp [rootOrdinaryBridgeGrid]
    ring
  unfold radialClosedGridGapSum ordinaryBridgeGapSumInOrder
  simp_rw [hGap, rootOrdinaryBridgeGrid_height]
  dsimp [rootOrdinaryBridgeGrid]
  ring

end WP.V5.Brownian.MeasuredReroot
