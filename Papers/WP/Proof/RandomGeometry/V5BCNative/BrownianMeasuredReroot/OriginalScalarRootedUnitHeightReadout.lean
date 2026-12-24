import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarUnitClockPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeRadialOrderedSampleLaw

/-! The original minimum-rooted scalar grid heights are actual evaluations of the
same original continuous minimum-rooted path at its rotated ordered sample clock. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev zeroTime : Time := ⟨0, le_rfl, zero_le_one⟩
private abbrev oneTime : Time := ⟨1, zero_le_one, le_rfl⟩

/-- Keep the genuine time-zero anchor but drop the terminal copy of the same point. -/
def scalarClosedClockAnchors (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) (i : Fin (n + 1)) : ℝ :=
  (scalarGridElapsed n Δ i.castSucc : ℝ)

private theorem strictMono_scalarGridElapsed (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) : StrictMono (scalarGridElapsed n Δ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [scalarGridElapsed_succ_sub]
  exact lt_add_of_pos_right _ (hΔ i)

private theorem strictMono_scalarClosedClockAnchors (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) : StrictMono (scalarClosedClockAnchors n Δ) := by
  intro i j hij
  exact_mod_cast strictMono_scalarGridElapsed n Δ hΔ (Fin.castSucc_lt_castSucc_iff.mpr hij)

private theorem scalarClosedClockAnchors_mem_Ico (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) (hT : scalarGridDuration n Δ = 1) (i : Fin (n + 1)) :
    scalarClosedClockAnchors n Δ i ∈ Ico (0 : ℝ) 1 := by
  refine ⟨by unfold scalarClosedClockAnchors; positivity, ?_⟩
  have hi : i.castSucc < Fin.last (n + 1) := Fin.castSucc_lt_last _
  have h := strictMono_scalarGridElapsed n Δ hΔ hi
  rw [scalarGridElapsed_last, hT] at h
  exact_mod_cast h

theorem scalarClosedClockAnchors_of_originalOrderedClock (n : ℕ) {T : ℝ} (hT : 0 < T)
    {v : Fin n → ℝ} (hv : v ∈ originalOrderedClockTimes T n) :
    scalarClosedClockAnchors n (originalClockNNGrid n T v) = Fin.cons 0 v := by
  funext i
  rw [scalarClosedClockAnchors, scalarGridElapsed_originalClockNNGrid n hT hv]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have h : j.succ.castSucc = j.castSucc.succ := rfl
    rw [h]
    simp only [originalClockFullAnchors, Fin.cons_succ, Fin.snoc_castSucc]

private theorem originalScalarClosedGrid_height_at_its_clock (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (h0 : p (scalarGridAnchorTime n Δ 0) = 0)
    (i : Fin (n + 1)) :
    ordinaryBridgeClosedHeights n (discardOrdinaryBridgeGridEndpoints n
      (readScalarBridgeGrid n Δ p)) i =
      p (scalarGridAnchorTime n Δ i.castSucc) := by
  rw [← readScalarBridgeGrid_height_at_original_time n Δ p i.castSucc]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [← readScalarBridgeGrid_height_at_original_time n Δ p (0 : Fin (n + 2))] at h0
    exact h0.symm
  · have hj : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hj]
    rfl

private theorem rootOrdinaryBridgeGrid_read_height (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (q : OrdinaryBridgeClosedGrid n) (i : Fin (n + 1)) :
    radialGridHeights n (rootOrdinaryBridgeGrid n σ q) i =
      ordinaryBridgeClosedHeights n q (σ i) - q.2 (σ (Fin.last n)) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Evaluate a continuous unit-clock path at the actual rotated clock, in its physical
sorted order. The total extension uses the same endpoint values on the closed unit clock. -/
def readOriginalRootedScalarClockHeights (n : ℕ) (u : Fin (n + 1) → ℝ) (a : Time)
    (p : C(Time, ℝ)) : Fin (n + 1) → ℝ :=
  fun i => actualArityBridgeCircularRotation p (a.val : Circle)
    (projIcc 0 1 zero_le_one (sortedOriginalUniformTimes (n + 1) (originalClockRotate a.val ∘ u) i))

/-- On the genuine strict grid, the rotated actual scalar observations agree pointwise
with the original continuous scalar bridge rooted at its true minimum. -/
theorem originalRootedBridgeGridTest_read_actual_heights (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) (hT : scalarGridDuration n Δ = 1)
    (p : C(Iic (scalarGridDuration n Δ), ℝ))
    (h0 : p (scalarGridAnchorTime n Δ 0) = 0)
    (h1 : p (scalarGridAnchorTime n Δ (Fin.last (n + 1))) = 0)
    (hSupport : discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p) ∈
      ordinaryBridgeCyclicSupport n)
    (hDistinct : Function.Injective (readScalarBridgeGrid n Δ p).2.2)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    let b := originalScalarUnitPath (scalarGridDuration n Δ) hT p
    originalRootedBridgeGridTest n (F ∘ radialGridHeights n)
      (discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p)) =
    F (readOriginalRootedScalarClockHeights n (scalarClosedClockAnchors n Δ)
      (originalScalarUnitMinimumTime b) b) := by
  intro b
  let T := scalarGridDuration n Δ
  let a := originalScalarUnitMinimumTime b
  let u := scalarClosedClockAnchors n Δ
  let q := discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p)
  let t := originalScalarUnitTime T hT a
  have hUnit (i : Fin (n + 1)) : u i ∈ Ico (0 : ℝ) 1 :=
    scalarClosedClockAnchors_mem_Ico n Δ hΔ hT i
  have hBound (s : Iic T) : (s.val : ℝ) ≤ 1 := by
    have hs : s.val ≤ (1 : ℝ≥0) := by
      rw [← hT]
      exact s.property
    exact_mod_cast hs
  have hRead (s : Iic T) : b ⟨(s.val : ℝ), s.val.prop, hBound s⟩ = p s := by
    change p (originalScalarUnitTime T hT _) = p s
    apply congrArg p
    apply Subtype.ext
    exact Real.toNNReal_coe
  have haClose : (t.val : ℝ) = a.val := Real.coe_toNNReal _ a.2.1
  have hB0 : b zeroTime = 0 := by
    rw [← h0]
    apply congrArg p
    apply Subtype.ext
    change (0 : ℝ).toNNReal = scalarGridElapsed n Δ 0
    rw [scalarGridElapsed_zero, Real.toNNReal_zero]
  have hB1 : b oneTime = 0 := by
    rw [← h1]
    apply congrArg p
    apply Subtype.ext
    change (1 : ℝ).toNNReal = scalarGridElapsed n Δ (Fin.last (n + 1))
    rw [scalarGridElapsed_last, hT, Real.toNNReal_one]
  have ht : ∀ s, p t ≤ p s := by
    intro s
    have h := originalScalarUnitMinimumTime_minimizes b hB0 hB1
      ⟨(s.val : ℝ), s.val.prop, hBound s⟩
    rw [hRead] at h
    exact h
  obtain ⟨j, hjTime, hjMin, hjWinner⟩ :=
    readScalarBridgeGrid_winner_at_global n Δ p t ht hSupport hDistinct
  have hjStart : u j < a.val := by
    have hjLo : u j ≤ a.val := by
      rw [← haClose]; exact_mod_cast hjTime.1
    apply lt_of_le_of_ne hjLo
    intro he
    have hAt : scalarGridAnchorTime n Δ j.castSucc = t := by
      apply Subtype.ext
      apply NNReal.eq
      exact he.trans haClose.symm
    have hjLower := lt_min_iff.mp (hSupport j)
    have hp : ordinaryBridgeClosedHeights n q j = p t := by
      rw [originalScalarClosedGrid_height_at_its_clock n Δ p h0 j, hAt]
    have hLower : (readScalarBridgeGrid n Δ p).2.2 j < ordinaryBridgeClosedHeights n q j :=
      hjLower.1
    rw [hjMin, hp] at hLower
    exact (lt_irrefl (p t)) hLower
  have hjNext : j ≠ Fin.last n → a.val ≤ u (finRotate (n + 1) j) := by
    intro hne
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    have hRot : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [hRot, ← haClose]
    have hi : i.succ.castSucc = i.castSucc.succ := rfl
    change (t.val : ℝ) ≤ (scalarGridElapsed n Δ i.succ.castSucc : ℝ)
    rw [hi]
    exact_mod_cast hjTime.2
  have hOrder := originalClockRotate_winnerRotation_eq_sorted n u
    (strictMono_scalarClosedClockAnchors n Δ hΔ) hUnit j a.val hjStart hjNext
  rw [originalRootedBridgeGridTest_of_winner n j _ hjWinner]
  apply congrArg F
  funext i
  let k := ordinaryBridgeWinnerRotation n j i
  let x : Time := ⟨u k, (hUnit k).1, (hUnit k).2.le⟩
  have hx : b x = ordinaryBridgeClosedHeights n q k := by
    rw [originalScalarClosedGrid_height_at_its_clock n Δ p h0 k]
    apply congrArg p
    apply Subtype.ext
    change (u k).toNNReal = scalarGridElapsed n Δ k.castSucc
    exact Real.toNNReal_coe
  have ha : b a = (readScalarBridgeGrid n Δ p).2.2 j := hjMin.symm
  have hShift := congrFun hOrder i
  have hTime : originalClockRotate a.val (u k) ∈ Ico (0 : ℝ) 1 :=
    originalClockRotate_mem_unit ⟨a.2.1, originalScalarUnitMinimumTime_lt_one b⟩ (hUnit k)
  change radialGridHeights n (rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j) q) i =
    actualArityBridgeCircularRotation b (a.val : Circle)
      (projIcc 0 1 zero_le_one (sortedOriginalUniformTimes (n + 1)
        (originalClockRotate a.val ∘ u) i))
  rw [rootOrdinaryBridgeGrid_read_height, ordinaryBridgeWinnerRotation_last, ← hShift]
  rw [show projIcc 0 1 zero_le_one (originalClockRotate a.val (u k)) =
     ⟨originalClockRotate a.val x.val, hTime.1, hTime.2.le⟩ from
       projIcc_of_mem zero_le_one ⟨hTime.1, hTime.2.le⟩]
  rw [actualArityBridgeCircularRotation_originalClockRotate b hB0 hB1 a x
    (originalScalarUnitMinimumTime_lt_one b) (hUnit k).2]
  rw [hx, ha]
  rfl

end WP.V5.Brownian.MeasuredReroot
