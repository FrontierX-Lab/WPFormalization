import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFirstReturn

/-! Exact bounded indices and cut transitions on one finite permutation orbit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

section Indices

universe w
variable {A : Type w} [Finite A] (T : Equiv.Perm A) {n : ℕ}
  (hN : orderOf T = n) (hCycle : ∀ x y, T.SameCycle x y)

include hN hCycle in
private theorem singleCycle_loop_period (x : A) (i : ℕ) (h : (T^i) x = x) : n ∣ i := by
  rw [←hN,orderOf_dvd_iff_pow_eq_one]
  apply Equiv.ext
  intro y
  obtain ⟨k,hk⟩ := (hCycle x y).exists_nat_pow_eq
  rw [←hk,←Equiv.Perm.mul_apply,←pow_add,add_comm i k,pow_add,Equiv.Perm.mul_apply,h,
    Equiv.Perm.one_apply]

/-- Index each element by its unique place in one complete period of
the cycle, starting at the specified element. -/
def singleCycleIndex (x : A) : Fin n ≃ A :=
  Equiv.ofBijective (fun i : Fin n => (T^i.val) x) (by
    have hOrdered (i j : Fin n) (h : (T^i.val) x = (T^j.val) x) (hij : i.val ≤ j.val) :
        i = j := by
      have hj := j.isLt
      have hLoop : (T^(j.val-i.val)) x = x := by
        apply (T^i.val).injective
        rw [←Equiv.Perm.mul_apply,←pow_add,show i.val+(j.val-i.val)=j.val by omega]
        exact h.symm
      have hDvd := singleCycle_loop_period T hN hCycle x _ hLoop
      have hZero : j.val-i.val = 0 := Nat.eq_zero_of_dvd_of_lt hDvd (by omega)
      exact Fin.ext (by omega)
    constructor
    · intro i j h
      rcases le_total i.val j.val with hle | hle
      · exact hOrdered i j h hle
      · exact (hOrdered j i h.symm hle).symm
    · intro y
      obtain ⟨i,hi,h⟩ := (hCycle x y).exists_pow_eq'
      exact ⟨⟨i,hN ▸ hi⟩,h⟩)

@[simp] theorem singleCycleIndex_apply (x : A) (i : Fin n) :
    singleCycleIndex T hN hCycle x i = (T^i.val) x := rfl

theorem singleCycleIndex_symm_eq (x y : A) (i : Fin n) :
    (singleCycleIndex T hN hCycle x).symm y = i ↔ (T^i.val) x = y := by
  rw [Equiv.symm_apply_eq,singleCycleIndex_apply]
  exact eq_comm

/-- Changing the starting element subtracts its index modulo the
same exact period. -/
theorem singleCycleIndex_change_base (start x y : A) :
    let e := singleCycleIndex T hN hCycle start
    ((singleCycleIndex T hN hCycle x).symm y).val =
      ((e.symm y).val + n - (e.symm x).val) % n := by
  let e := singleCycleIndex T hN hCycle start
  let i := (e.symm x).val
  let j := (e.symm y).val
  have hn : 0 < n := Nat.zero_lt_of_lt (e.symm x).isLt
  let k : Fin n := ⟨(j+n-i)%n,Nat.mod_lt _ hn⟩
  have hX : (T^i) start = x := e.apply_symm_apply x
  have hY : (T^j) start = y := e.apply_symm_apply y
  have hAdd : (j+n-i)+i = j+n := by
    have hi := (e.symm x).isLt
    change i < n at hi
    omega
  have hPower : T^k.val = T^(j+n-i) := by
    change T^((j+n-i)%n) = _
    rw [←hN,pow_mod_orderOf]
  have hHit : (T^k.val) x = y := by
    rw [hPower,←hX,←Equiv.Perm.mul_apply,←pow_add,hAdd,pow_add,←hN,pow_orderOf_eq_one,
      mul_one,hY]
  exact congrArg Fin.val ((singleCycleIndex_symm_eq T hN hCycle x y k).mpr hHit)

/-- A cut with one entry and one exit occupies the interval between
those two actual elements in the cycle. -/
theorem singleCycle_cut_suffix (a b : A) (Q : A → Prop)
    (hNotA : ¬ Q a) (hB : Q b)
    (hEnter : ∀ x, ¬ Q x → Q (T x) → T x = b)
    (hExit : ∀ x, Q x → ¬ Q (T x) → T x = a) (y : A) :
    Q y ↔ (singleCycleIndex T hN hCycle a).symm b ≤
      (singleCycleIndex T hN hCycle a).symm y := by
  classical
  let e := singleCycleIndex T hN hCycle a
  let k := (e.symm b).val
  have hBound (i j : ℕ) (hi : i < n) (hj : j < n)
      (he : (T^i) a = (T^j) a) : i = j :=
    congrArg Fin.val (e.injective (show e ⟨i,hi⟩ = e ⟨j,hj⟩ from he))
  have hk : k < n := (e.symm b).isLt
  have hHit : (T^k) a = b := e.apply_symm_apply b
  have hThreshold (i : ℕ) (hi : i < n) : Q ((T^i) a) ↔ k ≤ i := by
    induction i with
    | zero =>
      rw [pow_zero,Equiv.Perm.one_apply]
      refine iff_of_false hNotA (fun h => hNotA ?_)
      have hk0 : k = 0 := by omega
      rw [hk0,pow_zero,Equiv.Perm.one_apply] at hHit
      exact hHit.symm ▸ hB
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      by_cases h : Q ((T^i) a)
      · have hK := (ih (by omega)).mp h
        refine iff_of_true ?_ (by omega)
        by_contra hNot
        have ha := hExit _ h hNot
        have ha' : (T^(i+1)) a = (T^0) a := by
          rw [pow_succ',Equiv.Perm.mul_apply,pow_zero,Equiv.Perm.one_apply]
          exact ha
        have hZero := hBound (i+1) 0 hi (by omega) ha'
        omega
      · constructor
        · intro he
          have hb := hEnter _ h he
          have hb' : (T^(i+1)) a = (T^k) a := by
            rw [pow_succ',Equiv.Perm.mul_apply,hb,hHit]
          exact (hBound (i+1) k hi hk hb').ge
        · intro he
          have hKi : ¬ k ≤ i := fun hn => h ((ih (by omega)).mpr hn)
          have hEq : i+1 = k := by omega
          rw [←Equiv.Perm.mul_apply,←pow_succ',hEq,hHit]
          exact hB
  change Q y ↔ k ≤ (e.symm y).val
  simpa only [show (T^(e.symm y).val) a = y from e.apply_symm_apply y] using
    hThreshold (e.symm y).val (e.symm y).isLt

end Indices

section Transitions

universe w
variable {A : Type w} [Finite A] (T : Equiv.Perm A) (P : A → Prop) [DecidablePred P]

/-- A new cut colour under first return must first appear at the
actual transition target, if that target belongs to the return set. -/
theorem firstReturn_transition_target (S Q : A → Prop) (a b : Subtype P)
    (hS : S a.val) (hStable : ∀ x, S x → S (T x))
    (hStep : ∀ x, S (T x) → ¬ Q x → Q (T x) → T x = b.val)
    (hBefore : ¬ Q a.val) (hAfter : Q (firstReturnPerm T P a).val) :
    firstReturnPerm T P a = b := by
  classical
  obtain ⟨k,hk,hHit,hEarlier⟩ := firstReturnPerm_exists_first T P a
  have hQ : ∃ i, Q ((T^i) a.val) := ⟨k,hHit.symm ▸ hAfter⟩
  let j := Nat.find hQ
  have hj : Q ((T^j) a.val) := Nat.find_spec hQ
  have hjk : j ≤ k := Nat.find_min' hQ (hHit.symm ▸ hAfter)
  have hjPos : 0 < j := by
    by_contra hn
    have hz : j = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz,pow_zero,Equiv.Perm.one_apply] at hj
    exact hBefore hj
  have hPrevious : ¬ Q ((T^(j-1)) a.val) := by
    intro he
    have hMin : j ≤ j-1 := Nat.find_min' hQ he
    omega
  have hInvariant (i : ℕ) : S ((T^i) a.val) := by
    induction i with
    | zero => exact hS
    | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact hStable _ ih
  have hSucc : (T^j) a.val = T ((T^(j-1)) a.val) := by
    rw [←Equiv.Perm.mul_apply,←pow_succ',show j-1+1=j by omega]
  have hb : (T^j) a.val = b.val := hSucc.trans (hStep _ (hSucc ▸ hInvariant j)
    hPrevious (hSucc ▸ hj))
  have he : j = k := by
    rcases lt_or_eq_of_le hjk with hlt | he
    · exact (hEarlier j hjPos hlt (hb.symm ▸ b.property)).elim
    · exact he
  rw [he,hHit] at hb
  exact Subtype.ext hb

end Transitions

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
