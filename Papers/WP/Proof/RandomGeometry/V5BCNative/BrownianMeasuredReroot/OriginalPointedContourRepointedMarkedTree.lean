import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedDyck
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRecoveredLabels

/-! Read the genuine spatial increments of the recovered red tree in
its original first-visit order, with the same three-valued edge marks
as the classical uniform labelled plane-tree family. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open DyckStep Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

local notation "DD" => RepointedDescendingDart c r
local notation "F" => c.repointedContourCycle p r
local notation "Flip" => c.repointedDiagonalFlip p r
local notation "G" => c.contour.successorGraph

/-- Read the actual new-point distance label, zeroed at the chosen
tree root corner. -/
def repointedTreeLabel (start : DD) (v : RepointedOldVertex r) : ℤ :=
  ((G).dist v.val r : ℤ) - (G).dist (c.dartVertex start.val) r

@[simp] theorem repointedTreeLabel_root (start : DD) :
    repointedTreeLabel c r start (c.repointedOldVertex r start) = 0 := by
  exact sub_self _

private def redIncrement (d : DD) : ℤ :=
  ((G).dist (c.dartVertex (Flip d).val) r : ℤ) -
    (G).dist (c.dartVertex d.val) r

private theorem redIncrement_bounds (d : DD) :
    -1 ≤ redIncrement c p r d ∧ redIncrement c p r d ≤ 1 := by
  have h := c.repointedDiagonalFlip_distance_step p r d
  unfold redIncrement
  rcases h with ⟨h₁,h₂⟩
  constructor <;> omega

/-- Record the signed change across one actual oriented red edge
in its original three-value code. -/
def repointedTreeEdgeMark (d : DD) : Fin 3 :=
  ⟨(redIncrement c p r d + 1).toNat,by
    obtain ⟨h₁,h₂⟩ := redIncrement_bounds c p r d
    have hn : 0 ≤ redIncrement c p r d + 1 := by omega
    have he := Int.toNat_of_nonneg hn
    omega⟩

/-- Reading the numerical mark recovers exactly the difference of the
actual distance labels at the endpoints of that red dart. -/
theorem repointedTreeEdgeMark_reads_label_diff (start d : DD) :
    ((repointedTreeEdgeMark c p r d).val : ℤ) - 1 =
      repointedTreeLabel c r start (c.repointedOldVertex r (Flip d)) -
        repointedTreeLabel c r start (c.repointedOldVertex r d) := by
  have hn := (redIncrement_bounds c p r d).1
  change (((redIncrement c p r d + 1).toNat : ℕ) : ℤ) - 1 = _
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ redIncrement c p r d + 1)]
  change redIncrement c p r d + 1 - 1 =
    (((G).dist (c.dartVertex (Flip d).val) r : ℤ) - (G).dist (c.dartVertex start.val) r) -
      (((G).dist (c.dartVertex d.val) r : ℤ) - (G).dist (c.dartVertex start.val) r)
  unfold redIncrement
  omega

/-- The signed mark occurs at the actual first visit across the red edge. -/
def repointedEdgeUpMark (root start : DD) (i : ℕ) : Option (Fin 3) :=
  if c.repointedContourDyckStep p r root start i = U then
    some (repointedTreeEdgeMark c p r (((F)^i) start))
  else none

private def repointedMarksPrefix (root start : DD) (k : ℕ) : List (Fin 3) :=
  (List.range k).filterMap (c.repointedEdgeUpMark p r root start)

private theorem repointedMarksPrefix_length (root start : DD) (k : ℕ) :
    (repointedMarksPrefix c p r root start k).length =
      ((List.range k).map (c.repointedContourDyckStep p r root start)).count U := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repointedMarksPrefix,List.range_succ,List.filterMap_append,List.length_append,List.map_append,
      List.count_append,←ih]
    by_cases h : c.repointedContourDyckStep p r root start k = U <;>
      simp [repointedMarksPrefix,repointedEdgeUpMark,h]

/-- The exact re-pointed diagonal contour reads an ordered plane tree
in the same finite family as the original arbitrary-degree input. -/
def repointedPlaneLabelledTree (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
    (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r) (start : DD) :
    WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.PlaneLabelledTree m := by
  let q := c.repointedPlaneShape p r m hN hV root hRoot start
  let marks := repointedMarksPrefix c p r root start n
  have h : marks.length = m := by
    rw [repointedMarksPrefix_length]
    exact q.property
  exact ⟨q,fun i => marks.get (Fin.cast h.symm i)⟩

/-- Encoding the recovered tree retains the actual list of first
visit marks in the original order. -/
theorem repointedPlaneLabelledTree_markOrder (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
    (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r) (start : DD) :
    List.ofFn (c.repointedPlaneLabelledTree p r m hN hV root hRoot start).2 =
      (List.range n).filterMap (c.repointedEdgeUpMark p r root start) := by
  let marks := repointedMarksPrefix c p r root start n
  have h : marks.length = m := by
    rw [repointedMarksPrefix_length]
    exact (c.repointedPlaneShape p r m hN hV root hRoot start).property
  change List.ofFn (fun i : Fin m => marks.get (Fin.cast h.symm i)) = marks
  exact (List.ofFn_congr h marks.get).symm.trans (List.ofFn_get marks)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
