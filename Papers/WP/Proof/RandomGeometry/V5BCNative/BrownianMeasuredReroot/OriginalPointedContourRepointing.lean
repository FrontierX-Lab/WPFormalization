import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedMarkedTree

/-! Re-point the actual successor map at one of its own vertices and
read the resulting classical ordered marked tree. The old oriented
root edge retains its direction in a separate bit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (r : Option V)

local notation "G" => c.contour.successorGraph
local notation "DD" => RepointedDescendingDart c r

private theorem dartVertex_surjective : Function.Surjective c.dartVertex := by
  rintro (_ | v)
  · obtain ⟨v,hv⟩ := c.contour.minimum_attained
    obtain ⟨i,rfl⟩ := c.visits v
    have hi := (c.target_eq_none_iff i).mpr hv
    exact ⟨(i,true),by simp [FiniteLabelledContour.dartVertex,edgeTarget,hi]⟩
  · obtain ⟨i,rfl⟩ := c.visits v
    exact ⟨(i,false),rfl⟩

private theorem incomingAtPoint_exists : ∃ d : DD, c.dartVertex (dartFlip d.val) = r := by
  obtain ⟨d,hd⟩ := dartVertex_surjective c r
  have hDart := (c.adjacent_iff_exists_dart _ _).mpr ⟨d,rfl,rfl⟩
  have hOne : (G).dist (c.dartVertex (dartFlip d)) r = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (hd ▸ hDart.symm)
  have hFlip : dartFlip (dartFlip d) = d := (dartFlip : Equiv.Perm (Dart n)).left_inv d
  exact ⟨⟨dartFlip d,by simp [repointedDescends,hFlip,hd,hOne,SimpleGraph.dist_self]⟩,by
    rwa [hFlip]⟩

/-- A distinguished original edge arriving at the new point, used to
read the recovered red tree independent of the directed map root. -/
def incomingAtPoint : DD := (incomingAtPoint_exists c r).choose

@[simp] theorem incomingAtPoint_endpoint :
    c.dartVertex (dartFlip (c.incomingAtPoint r).val) = r :=
  (incomingAtPoint_exists c r).choose_spec

/-- The decreasing direction of the old actual rooted edge. -/
def repointedRootCorner (oldRoot : Dart n) : DD :=
  (c.repointedDescendingDartEquivRank r).symm oldRoot.1

/-- The selected recovered corner retains the actual old root edge's
original index. -/
theorem repointedRootCorner_rank (oldRoot : Dart n) :
    (c.repointedRootCorner r oldRoot).val.1 = oldRoot.1 :=
  (c.repointedDescendingDartEquivRank r).apply_symm_apply oldRoot.1

/-- Re-pointing at the same actual map vertex gives the original
finite type of ordered spatial trees and an exact root direction bit. -/
def repointedMarkedTree (p : c.OppositeCornerPairing) (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (oldRoot : Dart n) :
    WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.PlaneLabelledTree m × Bool :=
  ⟨c.repointedPlaneLabelledTree p r m hN hV (c.incomingAtPoint r) (c.incomingAtPoint_endpoint r)
      (c.repointedRootCorner r oldRoot),
    oldRoot.2 != (c.repointedRootCorner r oldRoot).val.2⟩

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
