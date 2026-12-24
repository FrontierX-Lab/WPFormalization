import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Prod

/-! The two rational branch lifts over the split normalized conductor. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {C K : Type*} [CommRing C] [Field K]

def actualSplitConductorDiagonal : C →+* C × C := (RingHom.id C).prod (RingHom.id C)

/-- The rational points of the split conductor above a specified rational point. -/
def SplitConductorBranchFibre (origin : C →+* K) :=
  { branch : C × C →+* K // branch.comp actualSplitConductorDiagonal = origin }

private def projectedOrigin (origin : C →+* K) : Bool → SplitConductorBranchFibre origin
  | false => ⟨origin.comp (RingHom.fst C C), RingHom.ext fun _ => rfl⟩
  | true => ⟨origin.comp (RingHom.snd C C), RingHom.ext fun _ => rfl⟩

/-- Over a field the product conductor has exactly two points above the specified origin. -/
noncomputable def splitConductorBranchFibreEquiv (origin : C →+* K) :
    Bool ≃ SplitConductorBranchFibre origin := by
  refine Equiv.ofBijective (projectedOrigin origin) ⟨?_, ?_⟩
  · intro a b h
    have e := congrArg (fun branch : SplitConductorBranchFibre origin =>
      branch.val ((1 : C), 0)) h
    cases a <;> cases b <;> simp [projectedOrigin] at e ⊢
  · rintro ⟨f, hf⟩
    have diagonal (x : C) : f (x, x) = origin x := DFunLike.congr_fun hf x
    let left : C × C := (1, 0)
    let right : C × C := (0, 1)
    have hleft : (f left) ^ 2 = f left := by
      rw [← map_pow]
      exact congrArg f (by ext <;> simp [left])
    have hsum : f left + f right = 1 := by
      have h : left + right = 1 := by ext <;> simp [left, right]
      rw [← map_add, h, map_one]
    have decompose (x y : C) : (x, y) = left * (x, x) + right * (y, y) := by
      ext <;> simp [left, right]
    rcases eq_zero_or_one_of_sq_eq_self hleft with h | h
    · have hright : f right = 1 := by simpa only [h, zero_add] using hsum
      refine ⟨true, Subtype.ext (RingHom.ext fun p => ?_)⟩
      rcases p with ⟨x, y⟩
      change origin y = f (x, y)
      rw [decompose x y, map_add, map_mul, map_mul, diagonal x, diagonal y,
        h, hright, zero_mul, one_mul, zero_add]
    · have hright : f right = 0 := by
        have h' : 1 + f right = 1 := by simpa only [h] using hsum
        exact add_left_cancel (h'.trans (add_zero (1 : K)).symm)
      refine ⟨false, Subtype.ext (RingHom.ext fun p => ?_)⟩
      rcases p with ⟨x, y⟩
      change origin x = f (x, y)
      rw [decompose x y, map_add, map_mul, map_mul, diagonal x, diagonal y,
        h, hright, one_mul, zero_mul, add_zero]

end WP.AlgebraicGeometry.MarkedCurves
