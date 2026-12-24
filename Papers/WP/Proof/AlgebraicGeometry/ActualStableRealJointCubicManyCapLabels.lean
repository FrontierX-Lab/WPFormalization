import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapRestriction

/-! Label bookkeeping for a full set of disjoint pairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}

open Drop WP.External.TopPairing
open Collision (stable_succ)

def old : (m : ℕ) → Fin n → Fin (n + m)
  | 0 => id
  | m + 1 => fun u => (old m u).succ

theorem old_succ (m : ℕ) (u : Fin n) : old (m + 1) u = (old m u).succ := rfl

theorem old_val (m : ℕ) (u : Fin n) : (old m u).val = m + u.val := by
  induction m with
  | zero => simp [old]
  | succ m h => rw [old_succ,Fin.val_succ,h]; omega

theorem old_injective (m : ℕ) : Function.Injective (old (n := n) m) := by
  intro i j h
  have he := congrArg Fin.val h
  rw [old_val,old_val] at he
  exact Fin.ext (Nat.add_left_cancel he)

def liftFix0 (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquiv n).trans (Equiv.optionCongr τ)).trans (finSuccEquiv n).symm

@[simp] theorem lift_zero (τ : Equiv.Perm (Fin n)) : liftFix0 τ 0 = 0 := by
  simp [liftFix0]

@[simp] theorem lift_succ (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftFix0 τ j.succ = (τ j).succ := by simp [liftFix0]

def rotate (n : ℕ) : (m : ℕ) → Fin m → Equiv.Perm (Fin (n + m))
  | 0, j => Fin.elim0 j
  | 1, _ => Equiv.refl _
  | m + 2, j => Fin.cases (Equiv.refl _)
      (fun k => (liftFix0 (rotate n (m + 1) k)).trans (swapFresh (n + m))) j

theorem rotate_zero (n m : ℕ) : rotate n (m + 1) 0 = Equiv.refl _ := by
  cases m <;> rfl

theorem rotate_succ (n : ℕ) (j : Fin (m + 1)) :
    rotate n (m + 2) j.succ =
      (liftFix0 (rotate n (m + 1) j)).trans (swapFresh (n + m)) := rfl

theorem rotate_old (j : Fin m) (u : Fin n) : rotate n m j (old m u) = old m u := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [rotate_zero]; rfl
      change swapFresh (n + m) (liftFix0 (rotate n (m + 1) i)
        (old (m + 1) u).succ) = (old (m + 1) u).succ
      rw [lift_succ,ih,old_succ]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))

theorem rotate_self (n : ℕ) (j : Fin (m + 1)) :
    rotate n (m + 1) j ⟨j.val,by omega⟩ = 0 := by
  induction m with
  | zero => fin_cases j; rfl
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [rotate_zero]; rfl
    change swapFresh (n + m) (liftFix0 (rotate n (m + 1) i)
      (Fin.succ (⟨i.val,by omega⟩ : Fin (n + (m + 1))))) = 0
    rw [lift_succ,ih]
    exact Equiv.swap_apply_right _ _

attribute [local instance] finiteType

def cap (h : 2 < 2 * g + (n + m)) (j : Fin (m + 1)) (u : Fin n) (ε : ℝ) :
    (realDiagram (arrows h)).closedForms 2 :=
  movedClosed (arrows h) (atlas (stable_succ h)) (stable_succ h)
    (rotate n (m + 1) j) 2 (-cotangentForm (localized h (old m u) ε))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
