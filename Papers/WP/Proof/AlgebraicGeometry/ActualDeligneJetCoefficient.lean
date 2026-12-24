import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicPairing
import Mathlib.LinearAlgebra.Matrix.Block

/-! Taylor coefficients in a regular Cartier parameter along an augmented algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open scoped BigOperators
open Matrix

namespace Jets

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (t : A) (ε : A →ₐ[R] R)

def poly (c : Fin d → R) : A :=
  ∑ i, algebraMap R A (c i) * t ^ i.val

theorem poly_succ (c : Fin (d + 1) → R) :
    poly t c = algebraMap R A (c 0) + t * poly t (fun i : Fin d => c i.succ) := by
  rw [poly, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, poly, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ, pow_succ]
  ring

variable (ht : IsLeftRegular t) (hε : ε t = 0)

include ht hε in
theorem extract (j : Fin d) (c : Fin d → R) (u : A) (h : poly t c = t ^ j.val * u) :
    (∀ i, i < j → c i = 0) ∧ c j = ε u := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rw [poly_succ] at h
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero, pow_zero, one_mul] at h
      exact ⟨fun i hi => (Fin.not_lt_zero i hi).elim, by
        rw [← h, map_add, map_mul, hε, zero_mul, add_zero, ε.commutes]
        rfl⟩
    | succ j =>
      rw [Fin.val_succ, pow_succ', mul_assoc] at h
      have h0 := congrArg ε h
      rw [map_add, map_mul, map_mul, hε, zero_mul, zero_mul, add_zero, ε.commutes] at h0
      change c 0 = 0 at h0
      rw [h0, map_zero, zero_add] at h
      have hh := ih j (fun i => c i.succ) (ht h)
      refine ⟨?_, hh.2⟩
      intro i hi
      cases i using Fin.cases with
      | zero => exact h0
      | succ i => exact hh.1 i (Fin.succ_lt_succ_iff.mp hi)

include ht hε in
theorem leading (j : Fin d) (c : Fin d → R) (u : A)
    (h : t ^ d ∣ poly t c - t ^ j.val * u) :
    (∀ i, i < j → c i = 0) ∧ c j = ε u := by
  obtain ⟨a, ha⟩ := h
  have he : poly t c = t ^ j.val * (u + t ^ (d - j.val) * a) := by
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le j.isLt.le]
    exact (sub_eq_iff_eq_add'.mp ha)
  have hh := extract t ε ht hε j c _ he
  rw [map_add, map_mul, map_pow, hε, zero_pow (Nat.sub_pos_of_lt j.isLt).ne',
    zero_mul, add_zero] at hh
  exact hh

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
