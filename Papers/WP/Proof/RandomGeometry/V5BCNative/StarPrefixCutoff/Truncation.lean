import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonArea.MeasuredIsometry

/-! Shortening a literal full-child prefix retains a REAL terminal tree;
no cemetery is decoded, no direction or whole side tree is discarded. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCutoff
open Common FirstCut WP.V5.Brownian.BC.Geometry

theorem actual_prefix_tree_succ (h : ℕ) (ω : Trajectory) (T : AngleTree) :
    graftPrefix (h+1) (takePrefix (h+1) ω) T=
      if (ω 0).1 then
        .node (spineAngles (ω 0))
          (graftPrefix h (takePrefix h (fun i => ω (i+1))) T)
          (decode (sideTree (ω 0)).1 (sideTree (ω 0)).2)
      else
        .node (spineAngles (ω 0)) (decode (sideTree (ω 0)).1 (sideTree (ω 0)).2)
          (graftPrefix h (takePrefix h (fun i => ω (i+1))) T) := rfl

/-- No model/law premise: the terminal U is the exact residual subtree. -/
theorem actual_prefix_tree_truncate (k h : ℕ) (ω : Trajectory) (T : AngleTree) (hk : k≤h) :
    ∃ U : AngleTree, graftPrefix h (takePrefix h ω) T=graftPrefix k (takePrefix k ω) U := by
  induction k generalizing h ω with
  | zero => exact ⟨graftPrefix h (takePrefix h ω) T,rfl⟩
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨U,hU⟩ := ih h (fun i => ω (i+1)) (by omega)
      refine ⟨U,?_⟩
      rw [actual_prefix_tree_succ,actual_prefix_tree_succ,hU]

end WP.V5.Brownian.BC.StarPrefixCutoff
