import Papers.WP.Proof.Local.TwoRootSkeleton.Skeleton

/-! The independent two-root descriptor changes only its ONE physical
edge order. All genus/cusp arrays and both root labels remain identical. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.PairEdges
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton
variable {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
  (h : Fin (Fintype.card (Vertex p)+1)→ℕ)
  (sigma : Fin n→Fin (Fintype.card (Vertex p)+1))

/-- Literal complete cut-data equality. This is not a new model or a
measure identification supplied as a premise. -/
theorem twoRoot_cutData_edgePullback :
    (twoRootSkeleton p e).cutData h sigma=
      edgePullback ((twoRootSkeleton p (Equiv.refl _)).cutData h sigma) e:=by
  rfl

end WP.V5.Stage1.PairEdges
