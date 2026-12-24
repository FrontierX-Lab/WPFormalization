import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteCycleReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedDyck

/-! Bounded indices for the genuine recovered red contour boundary. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "DD" => RepointedDescendingDart c r
local notation "Red" => c.repointedContourCycle p r

/-- The exact recovered red boundary numbers its original decreasing
darts starting at the specified corner. -/
def repointedContourIndex (start : DD) : Fin n ≃ DD :=
  singleCycleIndex (Red) (c.repointedContourCycle_orderOf p r m hN hV root hRoot start)
    (c.repointedContourCycle_single_orbit p r m hN hV root hRoot) start

@[simp] theorem repointedContourIndex_apply (start : DD) (i : Fin n) :
    c.repointedContourIndex p r m hN hV root hRoot start i = ((Red)^i.val) start := rfl

local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot

@[simp] theorem repointedContourIndex_start (start : DD) : ((Index start).symm start).val = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt ((Index start).symm start).isLt
  have he : (Index start).symm start = ⟨0,hn⟩ := by
    apply (Index start).injective
    rw [(Index start).apply_symm_apply,c.repointedContourIndex_apply]
    simp
  exact congrArg Fin.val he

theorem repointedContourIndex_change_base (start x y : DD) :
    ((Index x).symm y).val = (((Index start).symm y).val + n -
      ((Index start).symm x).val) % n :=
  singleCycleIndex_change_base (Red)
    (c.repointedContourCycle_orderOf p r m hN hV root hRoot start)
    (c.repointedContourCycle_single_orbit p r m hN hV root hRoot) start x y

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
