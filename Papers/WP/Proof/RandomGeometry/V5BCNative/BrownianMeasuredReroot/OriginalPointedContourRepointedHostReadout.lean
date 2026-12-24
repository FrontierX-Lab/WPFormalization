import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedOrdinaryOrder

/-! A contour recovered after repointing reads the old corners and
the relative order of the incoming incidences at each of them. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u v
variable {V : Type u} {U : Type v} {n l : ℕ}
  (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2 * m) (hV : Nat.card V = m + 1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)
  (C : FiniteLabelledContour U l) (P : C.OppositeCornerPairing)

local notation "DD" => RepointedDescendingDart c r
local notation "Red" => c.repointedContourCycle p r
local notation "Host" => c.incomingHostCorner p r m hN hV
local notation "Rank" => c.incomingHostRank p r m hN hV
local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot

/-- The contour data established separately by the marked tree reconstruction. -/
structure RecoveredReadout where
  start : DD
  J : Fin l ≃ DD
  length : l = n
  indexed : ∀ i, J i = (Index start) (finCongr length i)
  opposite : ∀ i, J (P.flip i) = c.repointedDiagonalFlip p r (J i)
  point : ∀ i, C.target i = none ↔ c.dartVertex (dartFlip (J i).val) = r
  host : ∀ i (hi : c.dartVertex (dartFlip (J i).val) ≠ r),
    (C.target i).map J = some (Host (dartFlip (J i).val) hi)

namespace RecoveredReadout

variable {c p r m hN hV root hRoot C P}
  (Z : RecoveredReadout c p r m hN hV root hRoot C P)

/-- The recovered boundary advances by one actual descending dart. -/
theorem advance (i : Fin l) : Z.J (finRotate l i) = Red (Z.J i) := by
  have hh : (finRotate l i).val = (i.val + 1) % l := by
    rw [C.finRotate_eq_wrap_succ]
    rfl
  have hO : orderOf (Red) = n :=
    c.repointedContourCycle_orderOf p r m hN hV root hRoot Z.start
  rw [Z.indexed, Z.indexed, c.repointedContourIndex_apply, c.repointedContourIndex_apply]
  change ((Red)^(finRotate l i).val) Z.start = Red (((Red)^i.val) Z.start)
  rw [hh, show (i.val + 1) % l = (i.val + 1) % orderOf (Red) from
    congrArg (fun t => (i.val + 1) % t) (Z.length.trans hO.symm),
    pow_mod_orderOf, pow_succ', Equiv.Perm.mul_apply]

/-- A corner turn in the reconstructed plane tree is the original
first return to the decreasing darts at the vertex. -/
theorem turn (i : Fin l) :
    Z.J (P.cornerTurn C i) = c.repointedVertexRotation p r (Z.J i) := by
  let a := (finRotate l).symm i
  have ha := Z.advance a
  rw [show finRotate l a = i from (finRotate l).apply_symm_apply i] at ha
  change Z.J (P.flip a) = _
  rw [Z.opposite, ha]
  exact ((c.repointedVertexRotation p r).apply_symm_apply _).symm

/-- A cyclic rank from a specified corner coincides with the bounded
index when the red contour is read beginning at that corner. -/
theorem rank_index (i j : Fin l) :
    incomingRank i j = (((Index (Z.J i)).symm (Z.J j)).val : ℤ) := by
  rw [c.repointedContourIndex_change_base p r m hN hV root hRoot Z.start,
    Z.indexed, Z.indexed, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change ((j.val : ℤ) - i.val) % l = (((j.val + n - i.val) % n : ℕ) : ℤ)
  have hle : i.val ≤ j.val + n := by have := Z.length; omega
  rw [Int.natCast_mod, Int.ofNat_sub hle, Int.natCast_add, ← Z.length]
  rw [show (j.val : ℤ) + l - i.val = j.val - (i.val : ℤ) + l by omega, Int.add_emod_right]

theorem away {i j : Fin l} (hj : C.target j = some i) :
    c.dartVertex (dartFlip (Z.J j).val) ≠ r :=
  fun h => by have he := (Z.point j).mpr h; rw [hj] at he; contradiction

theorem host_iff (i j : Fin l) (hj : c.dartVertex (dartFlip (Z.J j).val) ≠ r) :
    C.target j = some i ↔ Host (dartFlip (Z.J j).val) hj = Z.J i := by
  have h := Z.host j hj
  cases ht : C.target j with
  | none => exact (hj ((Z.point j).mp ht)).elim
  | some k =>
    rw [ht, Option.map_some, Option.some.injEq] at h
    rw [← h, Equiv.apply_eq_iff_eq, Option.some.injEq]

/-- Incoming rank comparisons are exactly the comparisons in the original block. -/
theorem incoming_lt_iff {i j k : Fin l} (hj : C.target j = some i) (hk : C.target k = some i) :
    incomingRank i j < incomingRank i k ↔
      Rank (dartFlip (Z.J j).val) (Z.away hj) < Rank (dartFlip (Z.J k).val) (Z.away hk) := by
  have hj' := (Z.host_iff i j (Z.away hj)).mp hj
  have hk' := (Z.host_iff i k (Z.away hk)).mp hk
  have h := c.repointedContour_hostRank_lt_iff p r m hN hV root hRoot
    (Z.J j) (Z.J k) (Z.away hj) (Z.away hk) (hj'.trans hk'.symm)
  dsimp only at h
  rw [hj'] at h
  rw [Z.rank_index, Z.rank_index, Int.ofNat_lt, h]
  rfl

end RecoveredReadout
end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
