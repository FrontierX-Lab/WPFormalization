import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteCycleReadout

/-! A first return is determined by consecutive positions in the
bounded order of an actual finite cycle. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe w
variable {A : Type w} [Finite A] (T : Equiv.Perm A) {n : ℕ}
  (hN : orderOf T = n) (hCycle : ∀ x y, T.SameCycle x y)

/-- Advancing along the exact finite orbit adds to its bounded index
modulo the full period. -/
theorem singleCycleIndex_advance (origin x : A) (k : ℕ) :
    let e := singleCycleIndex T hN hCycle origin
    (e.symm ((T^k) x)).val = (k + (e.symm x).val) % n := by
  let e := singleCycleIndex T hN hCycle origin
  let i := (e.symm x).val
  let j : Fin n := ⟨(k+i)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt (e.symm x).isLt)⟩
  have hX : (T^i) origin = x := e.apply_symm_apply x
  have hJ : T^j.val = T^(k+i) := by
    change T^((k+i)%n) = _
    rw [←hN,pow_mod_orderOf]
  have hHit : (T^j.val) origin = (T^k) x := by
    rw [hJ,pow_add,Equiv.Perm.mul_apply,hX]
  exact congrArg Fin.val ((singleCycleIndex_symm_eq T hN hCycle origin _ j).mpr hHit)

variable (P : A → Prop) [DecidablePred P]

/-- Consecutive members of a return set in a full cyclic ordering
are related by the actual first-return permutation. The wrap case
uses the last and first members of the same ordering. -/
theorem firstReturn_of_ordered_successor (origin : A) (a b : Subtype P)
    (hNext : let rank := fun x => ((singleCycleIndex T hN hCycle origin).symm x).val
      if rank a.val < rank b.val then
        ∀ x : Subtype P, rank a.val < rank x.val → rank b.val ≤ rank x.val
      else ∀ x : Subtype P, rank x.val ≤ rank a.val ∧ rank b.val ≤ rank x.val) :
    firstReturnPerm T P a = b := by
  let e := singleCycleIndex T hN hCycle origin
  let rank : A → ℕ := fun x => (e.symm x).val
  let i := rank a.val
  let j := rank b.val
  have hi : i < n := (e.symm a.val).isLt
  have hj : j < n := (e.symm b.val).isLt
  let d := if i < j then j-i else j+n-i
  change (if i < j then ∀ x : Subtype P, i < rank x.val → j ≤ rank x.val else
    ∀ x : Subtype P, rank x.val ≤ i ∧ j ≤ rank x.val) at hNext
  have hD : 0 < d := by
    unfold d
    split <;> omega
  have hHitRank : rank ((T^d) a.val) = j := by
    rw [show rank ((T^d) a.val) = (d+i)%n from singleCycleIndex_advance T hN hCycle origin a.val d]
    by_cases h : i < j
    · rw [show d+i=j by simp only [d,ite_eq_left h]; omega,Nat.mod_eq_of_lt hj]
    · rw [show d+i=j+n by simp only [d,ite_eq_right h]; omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  have hLast : (T^d) a.val = b.val := e.symm.injective (Fin.ext hHitRank)
  apply firstReturnPerm_eq_of_first T P a b d hD hLast
  intro k hk hkd hp
  let x : Subtype P := ⟨(T^k) a.val,hp⟩
  have hK : rank x.val = (k+i)%n := singleCycleIndex_advance T hN hCycle origin a.val k
  by_cases h : i < j
  · rw [ite_eq_left h] at hNext
    have hdk : k < j-i := by simpa only [d,ite_eq_left h] using hkd
    rw [Nat.mod_eq_of_lt (by omega : k+i < n)] at hK
    have h := hNext x (by omega)
    omega
  · rw [ite_eq_right h] at hNext
    have hdk : k < j+n-i := by simpa only [d,ite_eq_right h] using hkd
    obtain ⟨hBefore,hAfter⟩ := hNext x
    by_cases hNoWrap : k+i < n
    · rw [Nat.mod_eq_of_lt hNoWrap] at hK
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ k+i),Nat.mod_eq_of_lt (by omega : k+i-n < n)] at hK
      omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
