import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedDartReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedTargetReadout

/-! The successor map of the actual repointed marked tree recovers
the old map rotation and the old directed root, without reordering darts. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2 * m) (hV : Nat.card V = m + 1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)
  (hm : 0 < m) (start : RepointedDescendingDart c r)

local notation "Tree" => c.repointedPlaneLabelledTree p r m hN hV root hRoot start
local notation "C" => originalPlaneLabelledTreeContour hm (Tree)
local notation "P" => originalPlaneLabelledTreePairing hm (Tree)
local notation "Jold" => c.repointedMarkedTree_downAt r p m hN hV root hRoot start
local notation "E" => c.repointedMarkedTree_dartEquiv r p m hN hV root hRoot start

/-- All the data for the rotation comparison are read from the very
same recovered marked tree. -/
def repointedMarkedTree_readout :
    RecoveredReadout c p r m hN hV root hRoot (C) (P) where
  start := start
  J := Jold
  length := (originalPlaneSpatialContour_duration (Tree)).trans hN.symm
  indexed _ := rfl
  opposite i := c.repointedMarkedTree_index_opposite_dart p r m hN hV root hRoot start i
  point i := c.repointedMarkedTree_target_none_iff p r m hN hV root hRoot hm start i
  host i hi := c.repointedMarkedTree_target_eq_host p r m hN hV root hRoot hm start i hi

/-- The original descending-dart equivalence preserves the rotation
of the actual recovered ordered, labelled contour. -/
theorem repointedMarkedTree_dartEquiv_rotate :
    Function.Semiconj (E) ((C).vertexRotation (P)) (c.vertexRotation p) :=
  (c.repointedMarkedTree_readout p r m hN hV root hRoot hm start).semiconj_rotation

/-- The actual downward incidence at time zero is the starting edge. -/
theorem repointedMarkedTree_downAt_zero :
    Jold ⟨0, (C).size_pos⟩ = start := by
  change ((c.repointedContourCycle p r)^0) start = start
  rw [pow_zero, Equiv.Perm.one_apply]

local notation "Anchor" => c.incomingAtPoint r
local notation "hAnchor" => c.incomingAtPoint_endpoint r
local notation "Start" => c.repointedRootCorner r
local notation "Repoint" => c.repointedMarkedTree r p m hN hV

/-- Restoring the saved orientation at the first recovered corner
restores the old directed root, including its orientation bit. -/
theorem repointedMarkedTree_dartEquiv_root (d : Dart n) :
    let C' := originalPlaneLabelledTreeContour hm (Repoint d).1
    c.repointedMarkedTree_dartEquiv r p m hN hV (Anchor) (hAnchor) (Start d)
      (⟨0, C'.size_pos⟩, (Repoint d).2) = d := by
  intro C'
  let a := Start d
  let i : RepointedMarkedTreeRank c r p m hN hV (Anchor) (hAnchor) a := ⟨0, C'.size_pos⟩
  let j := c.repointedMarkedTree_downAt r p m hN hV (Anchor) (hAnchor) a
  have hz : j i = a :=
    c.repointedMarkedTree_downAt_zero p r m hN hV (Anchor) (hAnchor) hm a
  change c.repointedDartEquiv r (j i, d.2 != a.val.2) = d
  rw [hz]
  exact (c.repointedDartEquiv r).apply_symm_apply d

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
