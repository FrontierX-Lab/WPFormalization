import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! The distinct original edges of a simple root path, in ancestry order.

Checkpoint reconstruction. Public declaration types were compared with the
original Lean artifacts. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External WP.RandomGeometry.PlanarCut

/-- An initial segment of a simple walk preserves the actual enumerated
cut edges and its two endpoints at each step. -/
theorem qAncestry_walk_prefix_edges {n r q : ℕ} (D : MulticurveCutData n r)
    {root v : Fin D.components} (p : (graph D).Walk root v) (hp : p.IsPath)
    (hq : q ≤ p.length) :
    ∃ ι : Fin q ↪ Fin r, ∀ i : Fin q,
      (D.edgeVertex (ι i, 0) = p.getVert i.val ∧ D.edgeVertex (ι i, 1) = p.getVert (i.val + 1)) ∨
      (D.edgeVertex (ι i, 1) = p.getVert i.val ∧ D.edgeVertex (ι i, 0) = p.getVert (i.val + 1)) := by
  classical
  have hh (i : Fin q) : ∃ e : Fin r,
      (D.edgeVertex (e, 0) = p.getVert i.val ∧ D.edgeVertex (e, 1) = p.getVert (i.val + 1)) ∨
      (D.edgeVertex (e, 1) = p.getVert i.val ∧ D.edgeVertex (e, 0) = p.getVert (i.val + 1)) :=
    (p.adj_getVert_succ (i.isLt.trans_le hq)).2
  choose ι hι using hh
  have hl (i : Fin q) : i.val ≤ p.length := i.isLt.le.trans hq
  have hr (i : Fin q) : i.val + 1 ≤ p.length := i.isLt.trans_le hq
  have hpos {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
      (he : p.getVert i = p.getVert j) : i = j := hp.getVert_injOn hi hj he
  refine ⟨⟨ι, ?_⟩, hι⟩
  intro i j hij
  apply Fin.ext
  have hei := hι i
  rw [hij] at hei
  rcases hei with ⟨hi0, hi1⟩ | ⟨hi1, hi0⟩
  all_goals rcases hι j with ⟨hj0, hj1⟩ | ⟨hj1, hj0⟩
  · exact hpos (hl i) (hl j) (hi0.symm.trans hj0)
  · have h₁ := hpos (hl i) (hr j) (hi0.symm.trans hj0)
    have h₂ := hpos (hr i) (hl j) (hi1.symm.trans hj1)
    omega
  · have h₁ := hpos (hl i) (hr j) (hi1.symm.trans hj1)
    have h₂ := hpos (hr i) (hl j) (hi0.symm.trans hj0)
    omega
  · exact hpos (hl i) (hl j) (hi1.symm.trans hj1)

/-- Each retained waist separates exactly the earlier and later vertices
in the initial segment, relative to its planar side. -/
theorem qAncestry_path_vertex_side {n r q : ℕ} (D : MulticurveCutData n r)
    {root v : Fin D.components} (p : (graph D).Walk root v)
    (ι : Fin q ↪ Fin r)
    (hι : ∀ i : Fin q,
      (D.edgeVertex (ι i, 0) = p.getVert i.val ∧ D.edgeVertex (ι i, 1) = p.getVert (i.val + 1)) ∨
      (D.edgeVertex (ι i, 1) = p.getVert i.val ∧ D.edgeVertex (ι i, 0) = p.getVert (i.val + 1)))
    (e : Fin q) (U : Finset (Fin D.components)) (hU : D.IsSide (ι e) U)
    (hroot : root ∉ U) (m : ℕ) (hm : m ≤ q) :
    p.getVert m ∈ U ↔ e.val < m := by
  induction m with
  | zero => simp [hroot]
  | succ m ih =>
    let i : Fin q := ⟨m, by omega⟩
    have hprev := ih (by omega : m ≤ q)
    by_cases he : i = e
    · have hem : e.val = m := congrArg Fin.val he.symm
      have hnof : p.getVert m ∉ U := by
        intro h
        have := hprev.mp h
        omega
      have hcross := side_crossing D (ι e) U hU
      rw [← he] at hcross
      have hy : p.getVert (m + 1) ∈ U := by
        rcases hι i with ⟨h0, h1⟩ | ⟨h0, h1⟩
        all_goals
          rw [h0, h1] at hcross
          unfold Xor at hcross
          tauto
      exact iff_of_true hy (by omega)
    · have hn : ι i ≠ ι e := fun h => he (ι.injective h)
      have hc := side_mem_iff_of_ne D (ι e) (ι i) U hU hn
      have hm' : p.getVert m ∈ U ↔ p.getVert (m + 1) ∈ U := by
        rcases hι i with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1] at hc
          exact hc
        · rw [h0, h1] at hc
          exact hc.symm
      rw [← hm', hprev]
      have hne : e.val ≠ m := fun h => he (Fin.ext h.symm)
      omega

end WP.V5.EndpointCuts
