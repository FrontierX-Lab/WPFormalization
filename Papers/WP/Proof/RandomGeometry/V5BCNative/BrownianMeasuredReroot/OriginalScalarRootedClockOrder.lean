import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarGridStrictWinners
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformClockRotationDiscrepancy

/-! The actual ordered sample clock after moving the origin to a point inside the
original scalar bridge's winning gap. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.MeasuredReroot

private theorem originalClockRotate_strict_order_after_cut (n : ℕ)
    (a : ℝ) (u : Fin (n + 1) → ℝ) (hu : StrictMono u)
    (hUnit : ∀ i, u i ∈ Ico (0 : ℝ) 1) (c : Fin (n + 1))
    (hc : ∀ i, a ≤ u i ↔ c ≤ i) :
    StrictMono (fun i : Fin (n + 1) => originalClockRotate a (u (i + c))) := by
  intro i j hij
  have hs (k : Fin (n + 1)) (hk : k.val + c.val < n + 1) :
      (k + c).val = k.val + c.val := Fin.val_add_eq_of_add_lt hk
  have hl (k : Fin (n + 1)) (hk : ¬k.val + c.val < n + 1) :
      (k + c).val = k.val + c.val - (n + 1) := by
    rw [Fin.val_add_eq_ite, ite_eq_left (Nat.le_of_not_gt hk)]
  have hNotWrap (k : Fin (n + 1)) (hk : k.val + c.val < n + 1) :
      a ≤ u (k + c) := by
    apply (hc _).mpr
    change c.val ≤ (k + c).val
    rw [hs k hk]
    omega
  have hWrap (k : Fin (n + 1)) (hk : ¬k.val + c.val < n + 1) :
      ¬a ≤ u (k + c) := by
    rw [hc]
    change ¬c.val ≤ (k + c).val
    rw [hl k hk]
    have hv := k.isLt
    omega
  change i.val < j.val at hij
  by_cases hj : j.val + c.val < n + 1
  · have hi : i.val + c.val < n + 1 := by omega
    have hlt : i + c < j + c := by
      change (i + c).val < (j + c).val
      rw [hs i hi, hs j hj]
      omega
    change originalClockRotate a (u (i + c)) < originalClockRotate a (u (j + c))
    simp only [originalClockRotate, ite_eq_left (hNotWrap i hi), ite_eq_left (hNotWrap j hj)]
    linarith [hu hlt]
  · by_cases hi : i.val + c.val < n + 1
    · change originalClockRotate a (u (i + c)) < originalClockRotate a (u (j + c))
      simp only [originalClockRotate, ite_eq_left (hNotWrap i hi), ite_eq_right (hWrap j hj)]
      linarith [(hUnit (i + c)).2, (hUnit (j + c)).1]
    · have hlt : i + c < j + c := by
        change (i + c).val < (j + c).val
        rw [hl i hi, hl j hj]
        omega
      change originalClockRotate a (u (i + c)) < originalClockRotate a (u (j + c))
      simp only [originalClockRotate, ite_eq_right (hWrap i hi), ite_eq_right (hWrap j hj)]
      linarith [hu hlt]

private theorem ordinaryBridgeWinnerRotation_apply_add_next (n : ℕ) (j i : Fin (n + 1)) :
    ordinaryBridgeWinnerRotation n j i = i + finRotate (n + 1) j := by
  rw [finRotate_apply]
  change i + (j - Fin.last n) = i + (j + 1)
  rw [sub_eq_add_neg, Fin.neg_last]

/-- With the actual winning gap fixed, the physically shifted clock is strictly ordered
in exactly the cyclic order used by the original finite-grid rotation. -/
theorem originalClockRotate_winnerRotation_strictMono (n : ℕ)
    (u : Fin (n + 1) → ℝ) (hu : StrictMono u) (hUnit : ∀ i, u i ∈ Ico (0 : ℝ) 1)
    (j : Fin (n + 1)) (a : ℝ) (ha : u j < a)
    (hAfter : j ≠ Fin.last n → a ≤ u (finRotate (n + 1) j)) :
    StrictMono (fun i => originalClockRotate a (u (ordinaryBridgeWinnerRotation n j i))) := by
  by_cases hj : j = Fin.last n
  · subst j
    have hRot (i : Fin (n + 1)) : ordinaryBridgeWinnerRotation n (Fin.last n) i = i := by
      rw [ordinaryBridgeWinnerRotation_apply_add_next, finRotate_last, add_zero]
    have h (i : Fin (n + 1)) : ¬a ≤ u i :=
      not_le.mpr ((hu.monotone i.le_last).trans_lt ha)
    intro i k hik
    change originalClockRotate a (u (ordinaryBridgeWinnerRotation n (Fin.last n) i)) <
      originalClockRotate a (u (ordinaryBridgeWinnerRotation n (Fin.last n) k))
    rw [hRot, hRot, originalClockRotate, originalClockRotate, ite_eq_right (h i),
      ite_eq_right (h k)]
    linarith [hu hik]
  · let c := finRotate (n + 1) j
    have hCut (i : Fin (n + 1)) : a ≤ u i ↔ c ≤ i := by
      constructor
      · intro hi
        by_contra hci
        have hij : i ≤ j := by
          change i.val ≤ j.val
          have hlt : i.val < c.val := lt_of_not_ge hci
          have hc : c.val = j.val + 1 := coe_finRotate_of_ne_last hj
          omega
        exact (not_lt_of_ge hi) ((hu.monotone hij).trans_lt ha)
      · intro hi
        exact (hAfter hj).trans (hu.monotone hi)
    simp_rw [ordinaryBridgeWinnerRotation_apply_add_next]
    exact originalClockRotate_strict_order_after_cut n a u hu hUnit c hCut

/-- The physical minimum-rooted ordered clock equals the sorted actual rotated samples. -/
theorem originalClockRotate_winnerRotation_eq_sorted (n : ℕ)
    (u : Fin (n + 1) → ℝ) (hu : StrictMono u) (hUnit : ∀ i, u i ∈ Ico (0 : ℝ) 1)
    (j : Fin (n + 1)) (a : ℝ) (ha : u j < a)
    (hAfter : j ≠ Fin.last n → a ≤ u (finRotate (n + 1) j)) :
    (fun i => originalClockRotate a (u (ordinaryBridgeWinnerRotation n j i))) =
      sortedOriginalUniformTimes (n + 1) (originalClockRotate a ∘ u) := by
  change (originalClockRotate a ∘ u) ∘ ordinaryBridgeWinnerRotation n j = _
  unfold sortedOriginalUniformTimes
  exact (Tuple.comp_sort_eq_comp_iff_monotone).2
    (originalClockRotate_winnerRotation_strictMono n u hu hUnit j a ha hAfter).monotone

end WP.V5.Brownian.MeasuredReroot
