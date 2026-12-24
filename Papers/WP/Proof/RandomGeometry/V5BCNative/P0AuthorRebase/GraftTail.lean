import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftTrace

/-! The marked port receives the complete infinite tail at its actual spine index. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

theorem assemble_tracks (w : Spine 0) (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Trajectory) (m : ℕ)
    (hw : ∀ n, w.val (m + n) = assemble s x i f v n)
    (A : LeafNodeIndex s → TraceState → Prop)
    (hfin : ∀ j, j ≠ i → A j (entry (f j)))
    (hinf : ∀ k, (∀ n, w.val (k + n) = v n) → A i (.spine k)) :
    Tracks (.inr w) (.spine m) s x A := by
  induction s generalizing m with
  | nil =>
    cases i
    exact tracks_nil _ _ _ _ (hinf m hw)
  | node u l r hl hr =>
    cases u
    have h0 := hw 0
    cases i with
    | inl i =>
      rw [assemble_left] at h0 hw
      let t := graft r (rightCoordinates l r x) (fun j => f (.inr j))
      have h : w.val m = (true,(firstAngles l r x).swap,t) := h0
      refine tracks_node _ _ _ _ _ _ (.spine (m+1)) (entry t) ?_ ?_ ?_ ?_ ?_
      · change some (spineAngles (w.val m)) = _
        rw [h]
        rfl
      · rw [nextState,h]; rfl
      · rw [nextState,h]; rfl
      · refine hl _ i (fun j => f (.inl j)) (m+1) ?_ _ ?_ hinf
        · intro n
          rw [Nat.add_assoc, Nat.add_comm 1]
          exact hw (n+1)
        · exact fun j hj => hfin (.inl j) (fun e => hj (Sum.inl.inj e))
      · exact graft_tracks _ _ _ _ _ fun j => hfin (.inr j) (by simp)
    | inr i =>
      rw [assemble_right] at h0 hw
      let t := graft l (leftCoordinates l r x) (fun j => f (.inl j))
      have h : w.val m = (false,firstAngles l r x,t) := h0
      refine tracks_node _ _ _ _ _ _ (entry t) (.spine (m+1)) ?_ ?_ ?_ ?_ ?_
      · change some (spineAngles (w.val m)) = _
        rw [h]
        rfl
      · rw [nextState,h]; rfl
      · rw [nextState,h]; rfl
      · exact graft_tracks _ _ _ _ _ fun j => hfin (.inl j) (by simp)
      · refine hr _ i (fun j => f (.inr j)) (m+1) ?_ _ ?_ hinf
        · intro n
          rw [Nat.add_assoc, Nat.add_comm 1]
          exact hw (n+1)
        · exact fun j hj => hfin (.inr j) (fun e => hj (Sum.inr.inj e))

end WP.V5.Brownian.BC.P0AuthorRebase
