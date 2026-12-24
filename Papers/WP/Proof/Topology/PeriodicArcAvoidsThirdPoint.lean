import Papers.WP.Proof.Topology.FinitePeriodicConsecutiveIntervals
import Mathlib.Algebra.Order.ToIntervalMod

/-! Between two distinct actual circle phases there is a proper
closed arc that omits a third specified phase. -/

set_option autoImplicit false

open Set

namespace WP.Topology

/-- Choose a genuine oriented lift of one of the two arcs on a
periodically embedded circle, omitting the prescribed third point. -/
theorem periodic_embedded_arc_can_avoid_third {X : Type*}
    (f : ℝ → X) (P : ℝ) (hPeriod : Function.Periodic f P)
    (hInj : InjOn f (Ico 0 P)) (s t u : ℝ)
    (hs : s ∈ Ico 0 P) (ht : t ∈ Ico 0 P) (hu : u ∈ Ico 0 P)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ v : ℝ, f v = f t ∧ 0 < |v - s| ∧ |v - s| < P ∧ f u ∉ f '' uIcc s v := by
  by_cases hDirect : u ∈ uIcc s t
  · rcases lt_or_gt_of_ne hst with h | h
    · have hU : s < u ∧ u < t := by
        rw [uIcc_of_le h.le] at hDirect
        exact ⟨lt_of_le_of_ne hDirect.1 hsu,lt_of_le_of_ne hDirect.2 htu.symm⟩
      have hEnd : t - P < s := by linarith only [ht.2,hs.1]
      have hF : f (t - P) = f t := by
        rw [← hPeriod (t - P),sub_add_cancel]
      refine ⟨t-P,hF,abs_pos.mpr (sub_ne_zero.mpr hEnd.ne),?_,?_⟩
      · rw [abs_of_neg (sub_neg.mpr hEnd)]
        linarith only [h]
      · rintro ⟨x,hx,he⟩
        rw [uIcc_comm,uIcc_of_le hEnd.le] at hx
        by_cases hx₀ : 0 ≤ x
        · have hxP : x ∈ Ico 0 P := ⟨hx₀,hx.2.trans_lt hs.2⟩
          have he' := hInj hxP hu he
          exact hU.1.not_ge (he' ▸ hx.2)
        · have hxP : x + P ∈ Ico 0 P := ⟨by linarith only [hx.1,ht.1],by linarith⟩
          have he' := hInj hxP hu ((hPeriod x).trans he)
          linarith only [hx.1,hU.2,he']
    · have hU : t < u ∧ u < s := by
        rw [uIcc_comm,uIcc_of_le h.le] at hDirect
        exact ⟨lt_of_le_of_ne hDirect.1 htu,lt_of_le_of_ne hDirect.2 hsu.symm⟩
      have hEnd : s < t + P := by linarith only [hs.2,ht.1]
      refine ⟨t+P,hPeriod t,abs_pos.mpr (sub_ne_zero.mpr hEnd.ne.symm),?_,?_⟩
      · rw [abs_of_pos (sub_pos.mpr hEnd)]
        linarith only [h]
      · rintro ⟨x,hx,he⟩
        rw [uIcc_of_le hEnd.le] at hx
        by_cases hxP : x < P
        · have hx' : x ∈ Ico 0 P := ⟨hs.1.trans hx.1,hxP⟩
          have he' := hInj hx' hu he
          exact hU.2.not_ge (he' ▸ hx.1)
        · have hx' : x-P ∈ Ico 0 P := ⟨sub_nonneg.mpr (not_lt.mp hxP),by
            linarith only [hx.2,ht.2]⟩
          have hEq : f (x-P) = f u := by
            rwa [← hPeriod (x-P),sub_add_cancel]
          have he' := hInj hx' hu hEq
          linarith only [hx.2,hU.1,he']
  · refine ⟨t,rfl,abs_pos.mpr (sub_ne_zero.mpr hst.symm),?_,?_⟩
    · have hlo : -P < t - s := by linarith only [ht.1,hs.2]
      have hhi : t - s < P := by linarith only [hs.1,ht.2]
      exact abs_lt.mpr ⟨hlo,hhi⟩
    · rintro ⟨x,hx,he⟩
      have hxP : x ∈ Ico 0 P := by
        have hSub : uIcc s t ⊆ Ico 0 P :=
          (ordConnected_Ico (a := (0 : ℝ)) (b := P)).uIcc_subset hs ht
        exact hSub hx
      exact hDirect (hInj hxP hu he ▸ hx)

end WP.Topology
