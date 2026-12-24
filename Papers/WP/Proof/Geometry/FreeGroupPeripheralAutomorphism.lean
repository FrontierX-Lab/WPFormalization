import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group

/-! An automorphism of a two-generator free group fixing the three
oriented peripheral conjugacy classes is inner. -/

set_option autoImplicit false

namespace WP.FreeGroupPeripheral

open FreeGroup
open List

private theorem norm_pow_cyclic {α : Type*} [DecidableEq α] (w : List (α × Bool))
    (hw : IsCyclicallyReduced w) (n : ℕ) : norm (mk w ^ n) = n * w.length := by
  rw [norm, toWord_pow, toWord_mk, hw.isReduced.reduce_eq,
    (hw.flatten_replicate n).isReduced.reduce_eq]
  simp

private theorem cyclic_length_le_of_isConj {α : Type*}
    {w v : List (α × Bool)} (hw : IsCyclicallyReduced w) (hv : IsCyclicallyReduced v)
    (h : IsConj (mk w) (mk v)) : v.length ≤ w.length := by
  classical
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have bound (n : ℕ) : n * v.length ≤ n * w.length + 2 * norm c := by
    have he : c * mk w ^ n * c⁻¹ = mk v ^ n := by
      simpa only [MulAut.conj_apply, hc] using map_pow (MulAut.conj c) (mk w) n
    have hnorm := (norm_mul_le (c * mk w ^ n) c⁻¹).trans
      (Nat.add_le_add_right (norm_mul_le c (mk w ^ n)) _)
    rw [he, norm_inv_eq, norm_pow_cyclic v hv, norm_pow_cyclic w hw] at hnorm
    omega
  by_contra! hlt
  let n := 2 * norm c + 1
  have hle := Nat.mul_le_mul_left n (show w.length + 1 ≤ v.length by omega)
  rw [Nat.mul_succ] at hle
  have hBound := hle.trans (bound n)
  dsimp only [n] at hBound
  omega

private theorem signed_letter_commute (b s : Bool) : Commute (mk [(b, s)]) (of b) := by
  cases s
  · simpa only [of, inv_mk, invRev, map_cons, map_nil, reverse_singleton, Bool.not_true] using
      (Commute.refl (of b)).inv_left
  · exact Commute.refl (of b)

private theorem reduced_peripheral_conjugate_word {w : List (Bool × Bool)}
    (hw : IsReduced w) {first last : Bool × Bool}
    (hHead : w.head? = some first) (hLast : w.getLast? = some last)
    (hFirst : first.1 ≠ false) (hFinal : last.1 ≠ true) :
    IsCyclicallyReduced ([(false, true)] ++ w ++ [(true, true)] ++ invRev w) := by
  have hInvHead : (invRev w).head? = some (last.1, !last.2) := by
    simp [invRev, List.head?_reverse, List.getLast?_map, hLast]
  have hInvLast : (invRev w).getLast? = some (first.1, !first.2) := by
    simp [invRev, List.getLast?_reverse, List.head?_map, hHead]
  have hwNonempty : w ≠ [] := by
    intro hz
    simp [hz] at hHead
  have hInvNonempty : invRev w ≠ [] := by
    intro hz
    simp [hz] at hInvHead
  have hBeforeMid : ([(false, true)] ++ w).getLast? = some last :=
    (List.getLast?_append_of_ne_nil _ hwNonempty).trans hLast
  have hAtMid : ([(false, true)] ++ w ++ [(true, true)]).getLast? = some (true, true) :=
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  have hEnd : ([(false, true)] ++ w ++ [(true, true)] ++ invRev w).getLast? =
      some (first.1, !first.2) :=
    (List.getLast?_append_of_ne_nil _ hInvNonempty).trans hInvLast
  refine ⟨?_, ?_⟩
  · change List.IsChain (fun a b : Bool × Bool => a.1 = b.1 → a.2 = b.2)
      ([(false, true)] ++ w ++ [(true, true)] ++ invRev w)
    apply List.IsChain.append
    · apply List.IsChain.append
      · apply List.IsChain.append (List.isChain_singleton _) hw
        simp [hHead, Ne.symm hFirst]
      · exact List.isChain_singleton _
      · intro x hx y hy e
        have hx' : last = x := by simpa only [hBeforeMid, Option.mem_some_iff] using hx
        have hy' : (true, true) = y := by simpa using hy
        subst x y
        exact False.elim (hFinal e)
    · change IsReduced (invRev w)
      rw [isReduced_iff_reduce_eq, reduce_invRev, hw.reduce_eq]
    · intro x hx y hy e
      have hx' : (true, true) = x := by simpa only [hAtMid, Option.mem_some_iff] using hx
      have hy' : (last.1, !last.2) = y := by simpa only [hInvHead, Option.mem_some_iff] using hy
      subst x y
      exact False.elim (hFinal e.symm)
  · intro x hx y hy e
    have hx' : (first.1, !first.2) = x := by simpa only [hEnd, Option.mem_some_iff] using hx
    have hy' : (false, true) = y := by simpa using hy
    subst x y
    exact False.elim (hFirst e)

/-- A two-generator free-group homomorphism preserving the conjugacy
classes of the generators and their product is a single conjugation. -/
theorem inner_of_preserves_peripheral_classes (f : FreeGroup Bool →* FreeGroup Bool)
    (h₀ : IsConj (of false) (f (of false))) (h₁ : IsConj (of true) (f (of true)))
    (h₂ : IsConj (of false * of true) (f (of false * of true))) :
    ∃ c, f = (MulAut.conj c).toMonoidHom := by
  classical
  let a := of false
  let b := of true
  let P (k : ℕ) := ∃ u v : FreeGroup Bool, u * a * u⁻¹ = f a ∧
    v * b * v⁻¹ = f b ∧ norm (u⁻¹ * v) = k
  have hExist : ∃ k, P k := by
    obtain ⟨u, hu⟩ := isConj_iff.mp h₀
    obtain ⟨v, hv⟩ := isConj_iff.mp h₁
    exact ⟨_, u, v, hu, hv, rfl⟩
  obtain ⟨u, v, hu, hv, hn⟩ := Nat.find_spec hExist
  let p := u⁻¹ * v
  have hHead : ∀ t, p.toWord.head? ≠ some (false, t) := by
    intro t ht
    let d := mk [(false, t)]
    have hd : Commute d a := signed_letter_commute false t
    have hU : (u * d) * a * (u * d)⁻¹ = f a := by
      rw [← hu, mul_inv_rev, mul_assoc u d a, hd.eq]
      group
    have hW : ((u * d)⁻¹ * v).toWord = p.toWord.tail := by
      rw [show (u * d)⁻¹ * v = d⁻¹ * p by simp [p, mul_inv_rev, mul_assoc]]
      simp only [d, inv_mk, invRev, map_cons, map_nil, reverse_singleton]
      rw [toWord_mk_mul_eq, Bool.not_not, ht, ite_eq_left rfl]
    have hLe := Nat.find_min' hExist (show P (norm ((u * d)⁻¹ * v)) from
      ⟨u * d, v, hU, hv, rfl⟩)
    change norm p = Nat.find hExist at hn
    rw [← hn, norm, norm, hW, List.length_tail] at hLe
    have hPos : 0 < p.toWord.length := by
      apply List.length_pos_iff_ne_nil.mpr
      intro hz
      simp [hz] at ht
    omega
  have hLast : ∀ t, p.toWord.getLast? ≠ some (true, t) := by
    intro t ht
    let d := mk [(true, t)]
    have hd : Commute d b := signed_letter_commute true t
    have hV : (v * d⁻¹) * b * (v * d⁻¹)⁻¹ = f b := by
      rw [← hv, mul_inv_rev, mul_assoc v d⁻¹ b, hd.inv_left.eq]
      group
    have hW : (u⁻¹ * (v * d⁻¹)).toWord = p.toWord.dropLast := by
      rw [← mul_assoc]
      change (p * d⁻¹).toWord = _
      simp only [d, inv_mk, invRev, map_cons, map_nil, reverse_singleton]
      rw [toWord_mul_mk_eq, Bool.not_not, ht, ite_eq_left rfl]
    have hLe := Nat.find_min' hExist (show P (norm (u⁻¹ * (v * d⁻¹))) from
      ⟨u, v * d⁻¹, hu, hV, rfl⟩)
    change norm p = Nat.find hExist at hn
    rw [← hn, norm, norm, hW, List.length_dropLast] at hLe
    have hPos : 0 < p.toWord.length := by
      apply List.length_pos_iff_ne_nil.mpr
      intro hz
      simp [hz] at ht
    omega
  have hp : p = 1 := by
    by_contra hp
    have hw : p.toWord ≠ [] := fun h => hp (toWord_eq_nil_iff.mp h)
    let first := p.toWord.head hw
    let last := p.toWord.getLast hw
    have hf : p.toWord.head? = some first := List.head?_eq_some_head hw
    have hl : p.toWord.getLast? = some last := List.getLast?_eq_some_getLast hw
    have hF : first.1 ≠ false := by
      intro he
      exact hHead first.2 (hf.trans (congrArg some (Prod.ext he rfl)))
    have hL : last.1 ≠ true := by
      intro he
      exact hLast last.2 (hl.trans (congrArg some (Prod.ext he rfl)))
    let word := [(false, true)] ++ p.toWord ++ [(true, true)] ++ invRev p.toWord
    have hWord : IsCyclicallyReduced word :=
      reduced_peripheral_conjugate_word isReduced_toWord hf hl hF hL
    have hBase : IsCyclicallyReduced ([(false, true), (true, true)] : List (Bool × Bool)) := by
      simp [IsCyclicallyReduced]
    have hEval : mk word = a * p * b * p⁻¹ := by
      simp only [word, ← mul_mk, mk_toWord, ← inv_mk]
      rfl
    have hProduct : u * mk word * u⁻¹ = f (a * b) := by
      rw [hEval, _root_.map_mul f, ← hu, ← hv]
      dsimp only [p]
      group
    have hc : IsConj (mk [(false, true), (true, true)]) (mk word) :=
      h₂.trans (isConj_iff.mpr ⟨u, hProduct⟩).symm
    have hShort := cyclic_length_le_of_isConj hBase hWord hc
    have hPos : 0 < p.toWord.length := List.length_pos_iff_ne_nil.mpr hw
    simp only [word, List.length_append, List.length_cons, List.length_nil, invRev_length] at hShort
    omega
  have huv : u = v := inv_mul_eq_one.mp hp
  refine ⟨u, FreeGroup.ext_hom _ _ (fun i => ?_)⟩
  cases i
  · exact hu.symm
  · change f b = u * b * u⁻¹
    simpa only [← huv] using hv.symm

end WP.FreeGroupPeripheral
