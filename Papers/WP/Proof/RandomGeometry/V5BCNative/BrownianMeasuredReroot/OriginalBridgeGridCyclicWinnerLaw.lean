import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeGridWinnerTransport
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The same finite-grid transport for each possible cyclic winning gap
of the original closed ordinary bridge. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The cyclic enumeration that starts immediately after the original winning gap. -/
def ordinaryBridgeWinnerRotation (n : ℕ) (j : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.addRight (j - Fin.last n)

@[simp] theorem ordinaryBridgeWinnerRotation_last (n : ℕ) (j : Fin (n + 1)) :
    ordinaryBridgeWinnerRotation n j (Fin.last n) = j := by
  change Fin.last n + (j - Fin.last n) = j
  abel

private theorem ordinaryBridgeWinnerRotation_next (n : ℕ) (j i : Fin (n + 1)) :
    ordinaryBridgeWinnerRotation n j (finRotate (n + 1) i) =
      finRotate (n + 1) (ordinaryBridgeWinnerRotation n j i) := by
  simp only [finRotate_apply]
  change (i + 1) + (j - Fin.last n) = (i + (j - Fin.last n)) + 1
  abel

private theorem finRotate_castSucc_eq_succ (n : ℕ) (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ := by
  exact finRotate_of_lt i.isLt

/-- Below both physical endpoints of each gap on the original signed cyclic bridge. -/
def ordinaryBridgeCyclicSupport (n : ℕ) : Set (OrdinaryBridgeClosedGrid n) :=
  {p | ∀ i : Fin (n + 1), p.2 i < min (ordinaryBridgeClosedHeights n p i)
      (ordinaryBridgeClosedHeights n p (finRotate (n + 1) i))}

theorem ordinaryBridgeWinnerInOrder_rotation_iff (n : ℕ) (j : Fin (n + 1))
    (p : OrdinaryBridgeClosedGrid n) :
    p ∈ ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n j) ↔
      p ∈ ordinaryBridgeCyclicSupport n ∧ ∀ k : Fin (n + 1), k ≠ j → p.2 j < p.2 k := by
  let σ := ordinaryBridgeWinnerRotation n j
  let h := ordinaryBridgeClosedHeights n p
  have hj : σ (Fin.last n) = j := ordinaryBridgeWinnerRotation_last n j
  have hFirst : σ 0 = finRotate (n + 1) j := by
    rw [← hj, ← ordinaryBridgeWinnerRotation_next, finRotate_last]
  have hNext (i : Fin n) : σ i.succ = finRotate (n + 1) (σ i.castSucc) := by
    rw [← finRotate_castSucc_eq_succ n i, ordinaryBridgeWinnerRotation_next]
  change (p.2 (σ (Fin.last n)) < min (h (σ (Fin.last n))) (h (σ 0)) ∧
    ∀ i : Fin n, p.2 (σ (Fin.last n)) < p.2 (σ i.castSucc) ∧
      p.2 (σ i.castSucc) < min (h (σ i.castSucc)) (h (σ i.succ))) ↔ _
  simp only [hj, hFirst, hNext]
  constructor
  · rintro ⟨hLast, hInner⟩
    refine ⟨?_, ?_⟩
    · intro k
      obtain ⟨i, rfl⟩ := σ.surjective k
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simpa only [hj] using hLast
      · exact (hInner l).2
    · intro k hk
      obtain ⟨i, rfl⟩ := σ.surjective k
      refine Fin.lastCases ?_ (fun l => ?_) i hk
      · intro hne
        exact (hne hj).elim
      · intro _
        exact (hInner l).1
  · rintro ⟨hSupport, hWinner⟩
    exact ⟨hSupport j, fun i => ⟨hWinner (σ i.castSucc)
      (fun hi => Fin.castSucc_ne_last i (σ.injective (hi.trans hj.symm))),
      hSupport (σ i.castSucc)⟩⟩

/-- Distinct genuine gap minima give exactly one winning region. -/
theorem ordinaryBridgeCyclic_uniqueWinner (n : ℕ) (p : OrdinaryBridgeClosedGrid n)
    (hp : p ∈ ordinaryBridgeCyclicSupport n) (hd : Function.Injective p.2) :
    ∃! j, p ∈ ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n j) := by
  classical
  let s := Finset.univ.image p.2
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  let m := s.min' hs
  have hm : m ∈ s := Finset.min'_mem _ _
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  have hLeast (k : Fin (n + 1)) : p.2 j ≤ p.2 k := by
    rw [hj]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hWin (k : Fin (n + 1)) (hk : k ≠ j) : p.2 j < p.2 k :=
    lt_of_le_of_ne (hLeast k) (fun he => hk (hd he.symm))
  refine ⟨j, (ordinaryBridgeWinnerInOrder_rotation_iff n j p).2 ⟨hp, hWin⟩, ?_⟩
  intro k hk
  by_contra hne
  exact (not_lt_of_ge (hLeast k)) ((ordinaryBridgeWinnerInOrder_rotation_iff n k p).1 hk |>.2 j
    (Ne.symm hne))

/-- The same original total physical length in any cyclic enumeration. -/
theorem ordinaryBridgeGapSumInOrder_rotation (n : ℕ) (j : Fin (n + 1))
    (p : OrdinaryBridgeClosedGrid n) :
    ordinaryBridgeGapSumInOrder n (ordinaryBridgeWinnerRotation n j) p =
      ordinaryBridgeClosedGridGapSum n p := by
  let σ := ordinaryBridgeWinnerRotation n j
  let h := ordinaryBridgeClosedHeights n p
  let g (i : Fin (n + 1)) := h i + h (finRotate (n + 1) i) - 2 * p.2 i
  have hNext (i : Fin n) : σ i.succ = finRotate (n + 1) (σ i.castSucc) := by
    rw [← finRotate_castSucc_eq_succ n i, ordinaryBridgeWinnerRotation_next]
  have hStart : σ 0 = finRotate (n + 1) (σ (Fin.last n)) := by
    rw [← ordinaryBridgeWinnerRotation_next, finRotate_last]
  calc
    _ = (∑ i : Fin n, g (σ i.castSucc)) + g (σ (Fin.last n)) := by
      simp only [ordinaryBridgeGapSumInOrder, ← hNext, ← hStart, g, h, σ]
    _ = ∑ i : Fin (n + 1), g (σ i) := (Fin.sum_univ_castSucc (fun i => g (σ i))).symm
    _ = ∑ i : Fin (n + 1), g i := Equiv.sum_comp σ g
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, finRotate_last, finRotate_castSucc_eq_succ, h,
        ordinaryBridgeClosedGridGapSum, ordinaryBridgeClosedHeights, Fin.cons_zero, add_zero]

private theorem measurable_radialClosedGridGapSum (n : ℕ) :
    Measurable (radialClosedGridGapSum n) := by
  have hHeight (i : Fin (n + 1)) :
      Measurable (fun p : RadialGridData n => radialGridHeights n p i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd.fst
  unfold radialClosedGridGapSum
  refine (measurable_fst.add (Finset.measurable_sum _ fun i _ => ?_)).add (hHeight _)
  exact ((hHeight i.castSucc).add (hHeight i.succ)).sub
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd.snd))

/-- Any measurable weight of the total physical gap length is transported identically
from each winning branch of the true signed grid to the original radial support. -/
theorem ordinaryBridgeCyclic_winner_weight_lintegral (n : ℕ) (j : Fin (n + 1))
    (W : ℝ → ℝ≥0∞) (hW : Measurable W)
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n j),
      W (ordinaryBridgeClosedGridGapSum n p) *
        F (rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j) p)) =
    ∫⁻ q in radialGridDensitySupport n, W (radialClosedGridGapSum n q) * F q := by
  let σ := ordinaryBridgeWinnerRotation n j
  let E := radialGridDensitySupport n
  let f := rootOrdinaryBridgeGrid n σ
  have hE : MeasurableSet E := measurableSet_radialGridDensitySupport n
  have hpre : ordinaryBridgeWinnerInOrder n σ = f ⁻¹' E := by
    ext p
    exact (rootOrdinaryBridgeGrid_mem_support_iff n σ p).symm
  have hW' : Measurable (fun q : RadialGridData n => W (radialClosedGridGapSum n q) * F q) :=
    (hW.comp (measurable_radialClosedGridGapSum n)).mul hF
  have hl := (measurePreserving_rootOrdinaryBridgeGrid n σ).setLIntegral_comp_preimage hE hW'
  rw [← hpre] at hl
  simpa only [f, σ, radialClosedGridGapSum_rootOrdinaryBridgeGrid,
    ordinaryBridgeGapSumInOrder_rotation] using hl

end WP.V5.Brownian.MeasuredReroot
