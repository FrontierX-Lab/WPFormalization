import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedTree
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedVertexRotation

/-! The recovered plane tree has one contour cycle. Each red bridge
must be traversed in both directions by any closed face passing through
it, since every other red edge stays on one side of the bridge cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open SimpleGraph Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

local notation "DD" => RepointedDescendingDart c r
local notation "Flip" => c.repointedDiagonalFlip p r
local notation "R" => c.repointedVertexRotation p r
local notation "vertex" => repointedOldVertex c r

/-- Advance the recovered contour by traversing its red edge and
turning opposite to the inherited vertex rotation at the endpoint. -/
def repointedContourCycle : Equiv.Perm DD := (Flip).trans (R).symm

/-- Reconstructing at the old distinguished point returns the exact
next visit of the original cyclic tree contour. -/
theorem repointedContourCycle_original (i : Fin n) :
    c.repointedContourCycle p none (c.originalDescendingDart i) =
      c.originalDescendingDart (finRotate n i) := by
  change (c.repointedVertexRotation p none).symm
    (c.repointedDiagonalFlip p none (c.originalDescendingDart i)) =
      c.originalDescendingDart (finRotate n i)
  rw [c.repointedDiagonalFlip_original]
  apply (c.repointedVertexRotation p none).injective
  rw [Equiv.apply_symm_apply,c.repointedVertexRotation_original]
  simp only [OppositeCornerPairing.cornerTurn,Equiv.trans_apply,Equiv.symm_apply_apply]

local notation "F" => c.repointedContourCycle p r

variable (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)

include hN hV in
theorem repointedContourCycle_endpoint (d : DD) : vertex (F d) = vertex (Flip d) := by
  apply Subtype.ext
  exact ((c.repointedVertexRotation_sameCycle_iff p r m hN hV _ _).mp
    (sameCycle_symm_apply_left.mpr (SameCycle.refl R (Flip d))))

include hN hV in
/-- The recovered contour face of a red dart also contains the actual
opposite dart across its own recovered red edge. -/
theorem repointedContourCycle_sameCycle_flip (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (d : DD) : (F).SameCycle d (Flip d) := by
  classical
  let a := vertex d
  let b := vertex (Flip d)
  let J := (c.repointedDiagonalGraph p r root).deleteEdges {s(a,b)}
  have hT := c.repointedDiagonalGraph_isTree p r root hRoot m hN hV
  have hEdge := c.repointedDiagonal_mem_edgeSet p r root hRoot m hN hV d
  have hSep : ¬ J.Reachable a b :=
    isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) hEdge)
  apply Classical.byContradiction
  intro hNot
  have hStay (q : DD) (hFace : (F).SameCycle d q) (hOut : ¬ J.Reachable a (vertex q)) :
      ¬ J.Reachable a (vertex (F q)) := by
    intro hIn
    have hne : q ≠ d := by
      rintro rfl
      exact hOut (Reachable.refl a)
    have hne' : q ≠ Flip d := fun h => hNot (h ▸ hFace)
    have hAdj : J.Adj (vertex q) (vertex (Flip q)) := by
      apply deleteEdges_adj.mpr
      refine ⟨c.repointedDiagonal_mem_edgeSet p r root hRoot m hN hV q,?_⟩
      intro h
      have he : s(vertex q,vertex (Flip q)) = s(vertex d,vertex (Flip d)) := h
      rcases (c.repointedDiagonal_same_edge_iff p r root hRoot m hN hV q d).mp he with h | h
      · exact hne h
      · exact hne' h
    rw [repointedContourCycle_endpoint c p r m hN hV q] at hIn
    exact hOut (hIn.trans hAdj.symm.reachable)
  have hIter (k : ℕ) : ¬ J.Reachable a (vertex (((F)^k) (F d))) := by
    induction k with
    | zero =>
      change ¬ J.Reachable a (vertex (F d))
      rw [repointedContourCycle_endpoint c p r m hN hV d]
      exact hSep
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      have hFace : SameCycle (F) d (((F)^k) (F d)) :=
        sameCycle_pow_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _))
      exact hStay _ hFace ih
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos (F)).ne'
  have hk' : orderOf (F) = k+1 := hk
  have hPeriod : ((F)^k) (F d) = d := by
    rw [←Equiv.Perm.mul_apply,←pow_succ,←hk',pow_orderOf_eq_one,Equiv.Perm.one_apply]
  have h := hIter k
  rw [hPeriod] at h
  exact h (Reachable.refl a)

include hN hV in
private theorem repointedContourCycle_sameCycle_vertex (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (d e : DD) (h : vertex d = vertex e) :
    (F).SameCycle d e := by
  have hr := (c.repointedVertexRotation_sameCycle_iff p r m hN hV d e).mpr
     (congrArg Subtype.val h)
  have hInv : SameCycle (R)⁻¹ d e := hr.inv
  obtain ⟨k,hk⟩ := hInv.exists_nat_pow_eq
  rw [←hk]
  clear hk hInv hr h e
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    let q := (((R)⁻¹)^k) d
    have hStep : F (Flip q) = ((R)⁻¹) q := by
      change (R).symm (Flip (Flip q)) = (R).symm q
      have hFlip : Flip (Flip q) = q := (Flip).left_inv q
      exact congrArg (R).symm hFlip
    rw [←hStep]
    have hFace : SameCycle (F) q (Flip q) :=
      repointedContourCycle_sameCycle_flip c p r m hN hV root hRoot q
    exact ih.trans (sameCycle_apply_right.mpr hFace)

include hN hV in
/-- The exact contour of the recovered red plane tree is a single
orbit of its actual decreasing darts. -/
theorem repointedContourCycle_single_orbit (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (d e : DD) : (F).SameCycle d e := by
  have hT := c.repointedDiagonalGraph_isTree p r root hRoot m hN hV
  let graph := c.repointedDiagonalGraph p r root
  have hAlong {x y : RepointedOldVertex r} (w : graph.Walk x y) :
      ∀ d e : DD, vertex d = x → vertex e = y → (F).SameCycle d e := by
    induction w with
    | nil => exact fun d e hd he =>
        repointedContourCycle_sameCycle_vertex c p r m hN hV root hRoot d e (hd.trans he.symm)
    | cons h w ih =>
      intro d e hd he
      obtain ⟨q,hq,hq'⟩ :=
        (c.repointedDiagonalGraph_adj_iff_exists_dart p r root hRoot m hN hV _ _).mp h
      exact (repointedContourCycle_sameCycle_vertex c p r m hN hV root hRoot
        d q (hd.trans hq.symm)).trans ((repointedContourCycle_sameCycle_flip c p r m hN hV
          root hRoot q).trans (ih _ e hq' he))
  obtain ⟨w⟩ := hT.connected (vertex d) (vertex e)
  exact hAlong w d e rfl rfl

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
