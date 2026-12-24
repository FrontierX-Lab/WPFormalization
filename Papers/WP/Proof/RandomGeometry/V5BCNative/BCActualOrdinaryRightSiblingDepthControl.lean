import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityPhysicalGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingConcentration

/-! A long ancestral path has an exact shorter prefix in the original
preorder. The arity path at that original vertex detects its sum. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

/-- Taking any initial segment of an actual right-sibling ancestry
gives another actual ancestry of the same original ordinary tree. -/
theorem actualOrdinaryRightSiblingPaths_take_mem (t : OrdinaryExplorationTree)
    (p : List ℕ) (hp : p ∈ actualOrdinaryRightSiblingPaths t) (H : ℕ) :
    p.take H ∈ actualOrdinaryRightSiblingPaths t := by
  induction H generalizing t p with
  | zero =>
    rw [List.take_zero, actualOrdinaryRightSiblingPaths]
    exact List.mem_cons_self
  | succ H ih =>
    cases p with
    | nil => exact hp
    | cons a p =>
      rw [actualOrdinaryRightSiblingPaths] at hp ⊢
      obtain ⟨jk, hjk, hrest⟩ := List.mem_flatMap.mp
        ((List.mem_cons.mp hp).resolve_left (List.cons_ne_nil a p))
      obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hrest
      obtain ⟨hA, hQ⟩ := List.cons.inj hEq
      subst a
      subst p
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨jk, hjk, List.mem_map.mpr ⟨q.take H, ih _ q hq, rfl⟩⟩))

/-- If some original vertex has ordinary depth at least H, a vertex of
depth exactly H has the same first H right-sibling counts. -/
theorem actualOrdinaryRightSiblingPaths_exists_depth (t : OrdinaryExplorationTree)
    (p : List ℕ) (hp : p ∈ actualOrdinaryRightSiblingPaths t) (H : ℕ) (hH : H ≤ p.length) :
    ∃ q ∈ actualOrdinaryRightSiblingPaths t, q.length = H :=
  ⟨p.take H, actualOrdinaryRightSiblingPaths_take_mem t p hp H,
    List.length_take_of_le hH⟩

/-- Absent a large error below H, depth H forces a correspondingly
large normalized arity height at an exact original vertex. -/
theorem actualOrdinaryRightSiblingDepth_le_arityNorm (t : OrdinaryExplorationTree)
    (p : List ℕ) (hp : p ∈ actualOrdinaryRightSiblingPaths t) (H : ℕ) (hH : H ≤ p.length)
    (a : ℝ) (hError : t.val.val ∉ actualOrdinaryRightSiblingErrorBelow H a) :
    actualOrdinaryRightSiblingMean * (H : ℝ) - a ≤
      Real.sqrt ((ordinaryMarkedWordReadout t.val.val).length : ℝ) *
        ‖originalOrdinaryTreeArityPath t.val.val‖ := by
  obtain ⟨q, hq, hLen⟩ := actualOrdinaryRightSiblingPaths_exists_depth t p hp H hH
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
  have hL := (actualOrdinaryRightSiblingPaths_walk t).1
  rw [← ordinaryMarkedWordReadout_map_fst, List.length_map] at hL
  have hi' : i.val < (ordinaryMarkedWordReadout t.val.val).length :=
    i.isLt.trans_le hL.le
  obtain ⟨b, hb, hGrid, _⟩ := originalOrdinaryTreeArityPath_grid_ancestry t i.val hi'
  rw [List.getElem?_eq_getElem i.isLt] at hb
  have hqb : q = b := hi.symm.trans (Option.some.inj hb)
  subst b
  have hGood : |(q.sum : ℝ) - actualOrdinaryRightSiblingMean * (H : ℝ)| < a := by
    apply lt_of_not_ge
    intro hlarge
    exact hError ⟨t,rfl,q,hq,hLen.le,by simpa only [hLen] using hlarge⟩
  let r := Real.sqrt ((ordinaryMarkedWordReadout t.val.val).length : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.zero_lt_of_lt hi'))
  have hNorm := ContinuousMap.norm_coe_le_norm (originalOrdinaryTreeArityPath t.val.val)
    (actualMarkedBridgeArityGridTime hi'.le)
  rw [hGrid, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hNorm
  have hBound : (q.sum : ℝ) ≤ r * ‖originalOrdinaryTreeArityPath t.val.val‖ := by
    rw [mul_comm r]
    exact (div_le_iff₀ hr).1 (by simpa only [r, div_eq_inv_mul] using hNorm)
  linarith [(abs_lt.mp hGood).1]

end WP.V5.Brownian.BC.OrdinaryOffspring
