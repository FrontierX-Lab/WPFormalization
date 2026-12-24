import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteTreeBridgeDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedIndex

/-! The opposite visit of each true recovered red edge is the first
return to its initial height in the ordered depth contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm SimpleGraph

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "DD" => RepointedDescendingDart c r
local notation "Red" => c.repointedContourCycle p r
local notation "Flip" => c.repointedDiagonalFlip p r
local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot
local notation "Graph" => c.repointedDiagonalGraph p r root
local notation "Depth" => c.repointedContourDepth p r root
local notation "vertex" => c.repointedOldVertex r

/-- The actual opposite red edge visit, in the same contour indices. -/
def repointedContourOpposite (start : DD) : Equiv.Perm (Fin n) :=
  (Index start).trans ((Flip).trans (Index start).symm)

local notation "Opp" => c.repointedContourOpposite p r m hN hV root hRoot

/-- When the earlier red incidence is traversed, every intervening
rank has strictly greater depth until the exact opposite incidence
returns to the parent height. -/
theorem repointedContour_opposite_first_height_return (start : DD) (i : Fin n)
    (hi : i < Opp start i) :
    Depth start ((Opp start i).val+1) = Depth start i.val ∧
      ∀ k : ℕ, i.val < k → k ≤ (Opp start i).val → Depth start i.val < Depth start k := by
  let j := Opp start i
  let dart := fun k : ℕ => ((Red)^k) start
  let point := fun k : ℕ => vertex (dart k)
  let a := point i.val
  let b := vertex (Flip (dart i.val))
  let J := (Graph).deleteEdges {s(a,b)}
  have hT := c.repointedDiagonalGraph_isTree p r root hRoot m hN hV
  have hEdge : (Graph).Adj a b := c.repointedDiagonal_mem_edgeSet p r root hRoot m hN hV _
  have hBridge : ¬ J.Reachable a b := isBridge_iff.mp
    ((isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) hEdge)
  have hIndex (k : Fin n) : dart k.val = Index start k := rfl
  have hPair : (Index start) j = Flip ((Index start) i) := (Index start).apply_symm_apply _
  have hJ : dart j.val = Flip (dart i.val) := by rw [hIndex,hIndex,hPair]
  have hn : j.val < n := j.isLt
  have hi' : i.val < j.val := hi
  have hStep (k : ℕ) : point (k+1) = vertex (Flip (dart k)) := by
    change vertex (((Red)^(k+1)) start) = vertex (Flip (dart k))
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact c.repointedContourCycle_endpoint p r m hN hV (dart k)
  have hEnd : point (j.val+1) = a := by
    have hFlip : Flip (Flip (dart i.val)) = dart i.val := (Flip).left_inv _
    rw [hStep,hJ,hFlip]
  have hKeep (k : ℕ) (hk : k < n) (hne : k ≠ i.val) (hne' : k ≠ j.val) :
      J.Adj (point k) (point (k+1)) := by
    rw [hStep]
    apply deleteEdges_adj.mpr
    refine ⟨c.repointedDiagonal_mem_edgeSet p r root hRoot m hN hV (dart k),?_⟩
    rw [Set.mem_singleton_iff]
    intro he
    have hActual := (c.repointedDiagonal_same_edge_iff p r root hRoot m hN hV
      (dart k) (dart i.val)).mp he
    rcases hActual with heq | heq
    · apply hne
      have hPhysical := (hIndex ⟨k,hk⟩).symm.trans (heq.trans (hIndex i))
      exact congrArg Fin.val ((Index start).injective hPhysical)
    · apply hne'
      have hPhysical := (hIndex ⟨k,hk⟩).symm.trans ((heq.trans hJ.symm).trans (hIndex j))
      exact congrArg Fin.val ((Index start).injective hPhysical)
  have hSegment (u v : ℕ) (hUV : u ≤ v) (hv : v ≤ n)
      (hNo : ∀ k, u ≤ k → k < v → k ≠ i.val ∧ k ≠ j.val) : J.Reachable (point u) (point v) := by
    induction v with
    | zero =>
      have h := Nat.eq_zero_of_le_zero hUV
      subst u
      exact Reachable.refl _
    | succ v ih =>
      rcases eq_or_lt_of_le hUV with he | he
      · subst u
        exact Reachable.refl _
      · have hPrev := ih (by omega) (by omega) (fun k hk hl => hNo k hk (by omega))
        have hNo' := hNo v (by omega) (by omega)
        exact hPrev.trans (hKeep v (by omega) hNo'.1 hNo'.2).reachable
  have hFirst : point 0 = vertex start := by simp [point,dart]
  have hNear : J.Reachable a (vertex start) := by
    rw [←hFirst]
    exact (hSegment 0 i.val (Nat.zero_le _) i.isLt.le (fun k _ hk => ⟨by omega,by omega⟩)).symm
  have hFar (k : ℕ) (hk : i.val < k) (hkj : k ≤ j.val) : ¬ J.Reachable a (point k) := by
    intro he
    have hh := hSegment (i.val+1) k hk (hkj.trans hn.le) (fun q hq hq' => ⟨by omega,by omega⟩)
    rw [hStep i.val] at hh
    exact hBridge (he.trans hh.symm)
  refine ⟨congrArg ((Graph).dist (vertex start)) hEnd,?_⟩
  intro k hk hkj
  exact tree_distance_ge_across_bridge Graph a b hT hEdge hNear (hFar k hk hkj)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
