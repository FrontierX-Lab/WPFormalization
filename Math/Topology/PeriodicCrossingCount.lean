import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! Count the actual crossing times in one original period after a short-window removal. -/

section

/-! The crossing count for the original parameter is independent of its
period seam, so removal of a return crossing the old seam still decreases
the same natural-number measure. -/

noncomputable section
set_option autoImplicit false

open Function Set

namespace WP.Spectral.RelativeGeodesic

private abbrev window (E : Set ℝ) (a : ℝ) : Set ℝ := Ico a (a + 1) ∩ E

/-- Moving the seam preserves the literal crossing parameters modulo the
original unit period. -/
def periodicCrossingWindowEquiv (E : Set ℝ) (hE : Periodic (fun t => t ∈ E) 1)
    (a b : ℝ) : window E a ≃ window E b := by
  let hp : (0 : ℝ) < 1 := zero_lt_one
  have hMem (c t : ℝ) (ht : t ∈ E) : toIcoMod hp c t ∈ window E c := by
    refine ⟨toIcoMod_mem_Ico hp c t, ?_⟩
    have hShift := (hE.zsmul (toIcoDiv hp c t)) (toIcoMod hp c t)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hShift
    exact hShift ▸ ht
  exact
    { toFun := fun t => ⟨toIcoMod hp b t.val, hMem b t.val t.property.2⟩
      invFun := fun t => ⟨toIcoMod hp a t.val, hMem a t.val t.property.2⟩
      left_inv := fun t => Subtype.ext ((toIcoMod_toIcoMod hp a b t.val).trans
        ((toIcoMod_eq_self hp).mpr t.property.1))
      right_inv := fun t => Subtype.ext ((toIcoMod_toIcoMod hp b a t.val).trans
        ((toIcoMod_eq_self hp).mpr t.property.1)) }

/-- A local elimination of precisely the two hits of one short return
decreases the same count on the original based period by two. The new
crossing set is finite, and the discarded interval may straddle the
original seam. Preservation outside the discarded window is measured
in one period beginning at its left endpoint. -/
theorem ncard_periodic_crossings_after_removing_two
    (E E' : Set ℝ) (hE : Periodic (fun t => t ∈ E) 1)
    (hE' : Periodic (fun t => t ∈ E') 1)
    (hFinite : (Ico (0 : ℝ) 1 ∩ E).Finite)
    {a u v b : ℝ} (huv : u < v) (hShort : b < a + 1)
    (hOld : E ∩ Icc a b = {u, v}) (hNew : Disjoint E' (Icc a b))
    (hOutside : ∀ t ∈ Ico a (a + 1), t ∉ Icc a b → (t ∈ E' ↔ t ∈ E)) :
    (Ico (0 : ℝ) 1 ∩ E').Finite ∧
      (Ico (0 : ℝ) 1 ∩ E').ncard + 2 = (Ico (0 : ℝ) 1 ∩ E).ncard := by
  have hIn : Icc a b ⊆ Ico a (a + 1) :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hShort⟩
  let hOldBase : Finite (window E 0) := finite_coe_iff.mpr (by
    simpa only [zero_add, window] using hFinite)
  have hOldFinite : (window E a).Finite :=
    @Set.toFinite _ _ (Finite.of_equiv _ (periodicCrossingWindowEquiv E hE 0 a))
  have hPair : ({u, v} : Set ℝ) ⊆ window E a := by
    intro t ht
    have ht' : t ∈ E ∩ Icc a b := hOld.symm ▸ ht
    exact ⟨hIn ht'.2, ht'.1⟩
  have hNewWindow : window E' a = window E a \ {u, v} := by
    ext t
    change (t ∈ Ico a (a + 1) ∧ t ∈ E') ↔
      (t ∈ Ico a (a + 1) ∧ t ∈ E) ∧ t ∉ ({u, v} : Set ℝ)
    constructor
    · rintro ⟨ht, he⟩
      have hOut : t ∉ Icc a b := fun h => disjoint_left.mp hNew he h
      exact ⟨⟨ht, (hOutside t ht hOut).mp he⟩, fun h => hOut ((hOld.symm ▸ h : t ∈ E ∩ Icc a b).2)⟩
    · rintro ⟨⟨ht, he⟩, hn⟩
      have hOut : t ∉ Icc a b := fun h => hn (hOld ▸ ⟨he, h⟩)
      exact ⟨ht, (hOutside t ht hOut).mpr he⟩
  have hNewFinite : (window E' a).Finite := by
    rw [hNewWindow]
    exact hOldFinite.subset sdiff_subset
  let hNewLocal : Finite (window E' a) := finite_coe_iff.mpr hNewFinite
  have hCount := ncard_sdiff_add_ncard_of_subset hPair hOldFinite
  rw [← hNewWindow, ncard_pair huv.ne] at hCount
  have hOldPhase := ncard_congr' (periodicCrossingWindowEquiv E hE a 0)
  have hNewPhase := ncard_congr' (periodicCrossingWindowEquiv E' hE' a 0)
  have hFinBase : (window E' 0).Finite :=
    @Set.toFinite _ _ (Finite.of_equiv _ (periodicCrossingWindowEquiv E' hE' a 0))
  refine ⟨by simpa only [window, zero_add] using hFinBase, ?_⟩
  simpa only [hOldPhase, hNewPhase, zero_add, window] using hCount


end WP.Spectral.RelativeGeodesic

end
