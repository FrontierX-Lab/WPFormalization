import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspFrameIncidence

/-! Decompose the actual non-diagonal cusp cosets into their free,
integer-indexed right-period orbits. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (i j : Fin C.count)

local notation "Λ" => CuspCosets Γ C j
local notation "R" => leftPeripheralRightMultiply Γ C i j
local notation "q₀" => leftPeripheralCoset Γ C j 1

/-- The exceptional direction is the exact diagonal identity coset. -/
def IsDiagonalCuspCoset (q : Λ) : Prop := i = j ∧ q = q₀

abbrev OrdinaryCuspCoset := {q : Λ // ¬ IsDiagonalCuspCoset Γ C i j q}

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem original_right_period_fixes_diagonal (q : Λ) (m : ℤ)
    (h : IsDiagonalCuspCoset Γ C i j q) : R q m = q := by
  obtain ⟨rfl,rfl⟩ := h
  rw [leftPeripheralRightMultiply_mk,one_mul]
  exact (leftPeripheralCoset_eq_iff Γ C i _ _).mpr ⟨m,(mul_one _).symm⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem original_right_period_preserves_ordinary
    (q : OrdinaryCuspCoset Γ C i j) (m : ℤ) :
    ¬ IsDiagonalCuspCoset Γ C i j (R q.val m) := by
  intro h
  have hv := original_right_period_fixes_diagonal Γ C i j (R q.val m) (-m) h
  rw [leftPeripheralRightMultiply_add,add_neg_cancel,leftPeripheralRightMultiply_zero] at hv
  exact q.property (hv.symm ▸ h)

/-- Actual right periods, restricted to ordinary cosets. -/
def ordinaryRightPeriod (q : OrdinaryCuspCoset Γ C i j) (m : ℤ) :
    OrdinaryCuspCoset Γ C i j :=
  ⟨R q.val m,original_right_period_preserves_ordinary Γ C i j q m⟩

local notation "P" => ordinaryRightPeriod Γ C i j
local notation "Q" => OrdinaryCuspCoset Γ C i j

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem ordinaryRightPeriod_zero (q : Q) : P q 0 = q :=
  Subtype.ext (leftPeripheralRightMultiply_zero Γ C i j q.val)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem ordinaryRightPeriod_add (q : Q) (m n : ℤ) :
    P (P q m) n = P q (m+n) :=
  Subtype.ext (leftPeripheralRightMultiply_add Γ C i j q.val m n)

/-- Every ordinary left coset has distinct actual right periods. -/
theorem ordinaryRightPeriod_injective (q : Q) : Injective (P q) := by
  intro m n hmn
  have ht := congrArg (fun q' : Q => P q' (-n)) hmn
  rw [ordinaryRightPeriod_add,ordinaryRightPeriod_add,add_neg_cancel,ordinaryRightPeriod_zero] at ht
  have hNZ := (cusp_coset_lower_left_nonzero_iff Γ C i j q.val).mpr q.property
  have h0 := leftPeripheralRightMultiply_eq_self_implies_zero Γ C i j q.val (m + -n) hNZ
    (congrArg Subtype.val ht)
  omega

/-- Double cosets are the original left peripheral quotient modulo the
specified actual right periods, with the exceptional direction removed. -/
def ordinaryCuspDoubleCosetSetoid : Setoid Q where
  r q p := ∃ n : ℤ, P p n = q
  iseqv := ⟨fun q => ⟨0,ordinaryRightPeriod_zero Γ C i j q⟩,by
    rintro q p ⟨n,hn⟩
    refine ⟨-n,?_⟩
    rw [←hn,ordinaryRightPeriod_add,add_neg_cancel,ordinaryRightPeriod_zero],by
    rintro q p a ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨m+n,?_⟩
    rw [←ordinaryRightPeriod_add,hm,hn]⟩

abbrev OrdinaryCuspDoubleCoset := Quotient (ordinaryCuspDoubleCosetSetoid Γ C i j)

local notation "D" => OrdinaryCuspDoubleCoset Γ C i j
local notation "δ" q:max => Quotient.mk (ordinaryCuspDoubleCosetSetoid Γ C i j) q

private theorem doubleCoset_period (q : Q) (m : ℤ) : δ (P q m) = δ q := by
  apply Quotient.sound
  exact ⟨m,rfl⟩

/-- Choose a literal original coset in each double coset. Its integer
periods parameterize the complete set of ordinary original cosets. -/
def ordinaryCuspCosetPeriodEquiv : D × ℤ ≃ Q :=
  Equiv.ofBijective (fun p => P p.1.out p.2) (by
    constructor
    · intro p q h
      have hd : p.1 = q.1 := by
        calc
          p.1 = δ p.1.out := (Quotient.out_eq p.1).symm
          _ = δ (P p.1.out p.2) := (doubleCoset_period Γ C i j p.1.out p.2).symm
          _ = δ (P q.1.out q.2) := congrArg (fun a : Q => δ a) h
          _ = δ q.1.out := doubleCoset_period Γ C i j q.1.out q.2
          _ = q.1 := Quotient.out_eq q.1
      apply Prod.ext hd
      apply ordinaryRightPeriod_injective Γ C i j p.1.out
      change P p.1.out p.2 = P q.1.out q.2 at h
      rw [hd] at h ⊢
      exact h
    · intro q
      let p : D := δ q
      have hp : δ p.out = δ q := Quotient.out_eq p
      have hp' : δ q = δ p.out := hp.symm
      obtain ⟨n,hn⟩ := Quotient.exact hp'
      exact ⟨(p,n),hn⟩)

/-- The literal map of the orbit parameterization. -/
theorem ordinaryCuspCosetPeriodEquiv_apply (p : D × ℤ) :
    ordinaryCuspCosetPeriodEquiv Γ C i j p = P p.1.out p.2 := rfl

#print axioms ordinaryRightPeriod_injective
#print axioms ordinaryCuspCosetPeriodEquiv_apply

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
