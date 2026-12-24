import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFirstReturn
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourVertexCycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRecoverCornerRotation

/-! The recovered plane tree inherits the actual cyclic order of the
original quadrangulation at each surviving vertex. Skipping the
increasing darts gives exactly its ordered decreasing incidences. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

/-- Rotate through the actual vertex incidences until the next
decreasing dart. This is the red diagonal rotation after re-pointing. -/
def repointedVertexRotation : Equiv.Perm (RepointedDescendingDart c r) := by
  classical
  exact firstReturnPerm (c.vertexRotation p) (c.repointedDescends r)

/-- The recovered rotation retains exactly the original vertex cycles
on the surviving decreasing incidences. -/
theorem repointedVertexRotation_sameCycle_iff (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (a b : RepointedDescendingDart c r) :
    (c.repointedVertexRotation p r).SameCycle a b ↔ c.dartVertex a.val = c.dartVertex b.val := by
  classical
  exact (firstReturn_sameCycle_iff (c.vertexRotation p) _ a b).trans
    (c.vertexRotation_sameCycle_iff_dartVertex p m hN hV a.val b.val)

/-- At the original point the actual first return is exactly the old
corner rotation on the numbered original tree visits. -/
theorem repointedVertexRotation_original (i : Fin n) :
    c.repointedVertexRotation p none (c.originalDescendingDart i) =
      c.originalDescendingDart (p.cornerTurn c i) := by
  classical
  have h := c.vertexRotation_originalCorner_firstReturn p i
  apply firstReturnPerm_eq_of_first (c.vertexRotation p) (c.repointedDescends none)
    _ _ (c.incomingCount i + 1) (Nat.succ_pos _)
  · simpa only [Equiv.Perm.coe_pow,originalDescendingDart] using h.1
  · intro j hj hj'
    simpa only [Equiv.Perm.coe_pow,originalDescendingDart] using h.2 j hj hj'

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
