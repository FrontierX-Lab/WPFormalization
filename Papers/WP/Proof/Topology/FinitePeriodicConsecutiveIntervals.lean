import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-! A finite nonempty phase set of an actual periodic orbit has all
its consecutive cyclic gaps in a single translated real period. -/

set_option autoImplicit false

open Set

namespace WP.Topology

/-- The wrap-around successor is placed in the next period so the
original final arc has the same orientation as every other arc. -/
def periodicSuccessorTime (P : ℝ) {n : ℕ} (p : Fin (n + 1) ↪o ℝ) (i : Fin (n + 1)) : ℝ :=
  p (finRotate (n + 1) i) + if i = Fin.last n then P else 0

/-- Enumerate every real phase of a periodic discrete set once, with
exact arclength-oriented gaps and disjoint gap interiors. -/
theorem finite_periodic_consecutive_intervals (B : Set ℝ) (P : ℝ)
    (hPeriodic : ∀ x, x + P ∈ B ↔ x ∈ B)
    (hFinite : (B ∩ Ico 0 P).Finite) (hNonempty : (B ∩ Ico 0 P).Nonempty) :
    ∃ (n : ℕ) (p : Fin (n + 1) ↪o ℝ), range p = B ∩ Ico 0 P ∧
      (∀ i, p i < periodicSuccessorTime P p i ∧ periodicSuccessorTime P p i ≤ p 0 + P ∧
        periodicSuccessorTime P p i ∈ B ∧ Disjoint (Ioo (p i) (periodicSuccessorTime P p i)) B ∧
        (0 < n → periodicSuccessorTime P p i < p i + P)) ∧
      Pairwise (fun i j => Disjoint (Ioo (p i) (periodicSuccessorTime P p i))
        (Ioo (p j) (periodicSuccessorTime P p j))) := by
  classical
  let Q := hFinite.toFinset
  have hQ : (↑Q : Set ℝ) = B ∩ Ico 0 P := hFinite.coe_toFinset
  have hCard : 0 < Q.card := by
    apply Finset.card_pos.mpr
    obtain ⟨x,hx⟩ := hNonempty
    refine ⟨x,?_⟩
    change x ∈ (↑Q : Set ℝ)
    rwa [hQ]
  let n := Q.card - 1
  have hn : Q.card = n + 1 := by dsimp only [n]; omega
  let p := Q.orderEmbOfFin hn
  have hRange : range p = B ∩ Ico 0 P := (Q.range_orderEmbOfFin hn).trans hQ
  have hp (i : Fin (n + 1)) : p i ∈ B ∩ Ico 0 P := hRange ▸ mem_range_self i
  have hMin (i : Fin (n + 1)) : p 0 ≤ p i := p.monotone (Fin.zero_le i)
  have hNextVal (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : (finRotate (n + 1) i).val = i.val+1 := by
    have hi' : i.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      (fun h => hi (Fin.ext h))
    exact congrArg Fin.val (finRotate_of_lt hi')
  have hStop (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
      periodicSuccessorTime P p i = p (finRotate (n + 1) i) := by
    simp only [periodicSuccessorTime,hi,ite_false,add_zero]
  have hLast : periodicSuccessorTime P p (Fin.last n) = p 0 + P := by
    simp [periodicSuccessorTime]
  refine ⟨n,p,hRange,?_,?_⟩
  · intro i
    by_cases hi : i = Fin.last n
    · subst i
      rw [hLast]
      refine ⟨lt_of_lt_of_le (hp _).2.2 (le_add_of_nonneg_left (hp 0).2.1),le_rfl,
        (hPeriodic _).mpr (hp 0).1,?_,?_⟩
      · refine Set.disjoint_left.mpr ?_
        intro x hx hB
        by_cases hXP : x < P
        · obtain ⟨k,rfl⟩ := hRange.symm ▸ (show x ∈ B ∩ Ico 0 P from
            ⟨hB,(hp _).2.1.trans hx.1.le,hXP⟩)
          exact hx.1.not_ge (p.monotone (Fin.le_last k))
        · have hxB : x-P ∈ B := (hPeriodic _).mp (by simpa only [sub_add_cancel] using hB)
          have hx₀ : x-P ∈ Ico 0 P := ⟨sub_nonneg.mpr (not_lt.mp hXP),by
            linarith only [hx.2,(hp 0).2.2]⟩
          obtain ⟨k,hk⟩ := hRange.symm ▸ (show x-P ∈ B ∩ Ico 0 P from ⟨hxB,hx₀⟩)
          exact (not_lt_of_ge (hMin k)) (by linarith only [hk,hx.2])
      · intro hn₀
        exact add_lt_add_left (p.strictMono (show (0 : Fin (n + 1)) < Fin.last n from hn₀)) P
    · rw [hStop i hi]
      have hIdx : i < finRotate (n + 1) i := by
        change i.val < _
        rw [hNextVal i hi]
        exact Nat.lt_succ_self _
      refine ⟨p.strictMono hIdx,(hp _).2.2.le.trans (le_add_of_nonneg_left (hp 0).2.1),
        (hp _).1,?_,fun _ => (hp _).2.2.trans_le (le_add_of_nonneg_left (hp i).2.1)⟩
      refine Set.disjoint_left.mpr ?_
      intro x hx hB
      obtain ⟨k,rfl⟩ := hRange.symm ▸ (show x ∈ B ∩ Ico 0 P from
        ⟨hB,(hp _).2.1.trans hx.1.le,hx.2.trans (hp _).2.2⟩)
      have h₁ := p.lt_iff_lt.mp hx.1
      have h₂ := p.lt_iff_lt.mp hx.2
      change i.val < k.val at h₁
      change k.val < (finRotate (n + 1) i).val at h₂
      rw [hNextVal i hi] at h₂
      omega
  · intro i j hij
    suffices hOrder : ∀ i j : Fin (n + 1), i < j →
        Disjoint (Ioo (p i) (periodicSuccessorTime P p i))
          (Ioo (p j) (periodicSuccessorTime P p j)) by
      exact (lt_or_gt_of_ne hij).elim (hOrder i j) (fun h => (hOrder j i h).symm)
    intro v w hvw
    have hv : v ≠ Fin.last n := fun he => hvw.not_ge (he ▸ Fin.le_last w)
    have hLe : finRotate (n + 1) v ≤ w := by
      change (finRotate (n + 1) v).val ≤ w.val
      rw [hNextVal v hv]
      exact hvw
    rw [hStop v hv]
    refine Set.disjoint_left.mpr ?_
    intro x hv' hw'
    exact hv'.2.not_ge ((p.monotone hLe).trans hw'.1.le)

end WP.Topology
