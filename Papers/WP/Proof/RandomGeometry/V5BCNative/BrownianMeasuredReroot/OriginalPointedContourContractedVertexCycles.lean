import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSplitFacePermutation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedContourCycle

/-! The genuine diagonal contraction follows the ordered surviving
corners backwards around the one recovered red contour boundary. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "R" => c.vertexRotation p
local notation "C" => c.diagonalContractionRotation p r
local notation "Down" => c.repointedDescends r

/-- At decreasing corners, the contracted vertex order is precisely
the inverse recovered red contour order. -/
theorem diagonalContractionRotation_firstReturn : by
    classical
    exact firstReturnPerm (C) (Down) = (c.repointedContourCycle p r).symm := by
  classical
  apply Equiv.ext
  intro d
  let E := c.repointedVertexRotation p r
  let Delta := c.repointedDiagonalFlip p r
  obtain ⟨k,hPos,hHit,hNoEarly⟩ := firstReturnPerm_exists_first (R) (Down) d
  change (R^k) d.val = (E d).val at hHit
  have hPrefix (j : ℕ) (hj : j < k) : ((C)^j) d.val = (R^j) d.val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ' (C) j,pow_succ' (R) j,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        ih (by omega)]
      have hNo : ¬ Down (R ((R^j) d.val)) := by
        have h := hNoEarly (j+1) (by omega) hj
        rwa [pow_succ',Equiv.Perm.mul_apply] at h
      exact c.diagonalContractionRotation_of_up p r _ hNo
  have hHit' : ((C)^k) d.val = (Delta (E d)).val := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
    rw [hj,pow_succ',Equiv.Perm.mul_apply] at hHit
    rw [hj,pow_succ',Equiv.Perm.mul_apply,hPrefix j (by omega)]
    have hD : Down (R ((R^j) d.val)) := hHit.symm ▸ (E d).property
    rw [c.diagonalContractionRotation_of_down p r _ hD]
    exact congrArg (fun x : DD => (Delta x).val) (Subtype.ext hHit)
  have hNext := firstReturnPerm_eq_of_first (C) (Down) d (Delta (E d)) k hPos hHit'
    (fun j hj hj' => by rw [hPrefix j hj']; exact hNoEarly j hj hj')
  rw [hNext]
  change Delta (E d) = Delta.symm (E d)
  rfl

/-- All decreasing darts lie in the same contracted vertex orbit. -/
theorem diagonalContractionRotation_down_sameCycle (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (a b : DD) :
    (C).SameCycle a.val b.val := by
  classical
  apply (firstReturn_sameCycle_iff (C) (Down) a b).mp
  rw [diagonalContractionRotation_firstReturn]
  exact (c.repointedContourCycle_single_orbit p r m hN hV root hRoot a b).inv

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
