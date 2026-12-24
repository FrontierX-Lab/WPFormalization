import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixConsistency.BranchRecursion
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace WP.V5.Brownian.BC.PrefixConsistency
open Common Common.Followup FirstCut

theorem actualPrefix_zero (q : MarkedFiniteTree) (p : PrefixData 0) :
    actualPrefixCode 0 q = Sum.inr p := by
  obtain ⟨p',hp⟩ := (actualPrefix_live_iff 0 q).mpr (by simp [WP.V5.BC.markedPrefix])
  rw [hp]
  apply congrArg Sum.inr
  funext i
  exact Fin.elim0 i

/-- Every earlier live prefix is the literal truncation of the SAME original
full-side-tree coordinates. All marks, both child orientations and the
actual early-tip cemetery are preserved by the original algorithm. -/
theorem actualPrefix_live_take (h : ℕ) (q : MarkedFiniteTree) (p : PrefixData h)
    (hp : actualPrefixCode h q = Sum.inr p) (k : ℕ) (hk : k ≤ h) :
    actualPrefixCode k q = Sum.inr (fun i => p ⟨i.val,lt_of_lt_of_le i.isLt hk⟩) := by
  induction h generalizing q k with
  | zero =>
    have he : k = 0 := by omega
    subst k
    exact actualPrefix_zero q _
  | succ h ih =>
    cases k with
    | zero => exact actualPrefix_zero q _
    | succ k =>
      rcases q with ⟨s,x,j⟩
      cases s with
      | nil =>
        have hc := (actualPrefix_cemetery_iff (h+1) ⟨.nil,(x,j)⟩).mpr (by rfl)
        rw [hc] at hp
        cases hp
      | node u l r =>
        cases u
        induction j using Fin.addCases with
        | left j =>
          rw [actualPrefix_node_left] at hp
          cases hc : actualPrefixCode h ⟨l,((WP.V5.BC.splitBranch l r x).2.1,j)⟩ with
          | inl u =>
            cases u
            rw [hc] at hp
            cases hp
          | inr pp =>
            rw [hc] at hp
            have he : Fin.cons (leftStep l r x) pp = p := Sum.inr.inj hp
            subst p
            rw [actualPrefix_node_left,ih _ _ hc k (by omega)]
            apply congrArg Sum.inr
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ i => rfl
        | right j =>
          rw [actualPrefix_node_right] at hp
          cases hc : actualPrefixCode h ⟨r,((WP.V5.BC.splitBranch l r x).2.2,j)⟩ with
          | inl u =>
            cases u
            rw [hc] at hp
            cases hp
          | inr pp =>
            rw [hc] at hp
            have he : Fin.cons (rightStep l r x) pp = p := Sum.inr.inj hp
            subst p
            rw [actualPrefix_node_right,ih _ _ hc k (by omega)]
            apply congrArg Sum.inr
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ i => rfl

/-- Matching one observed prefix proves matching at EVERY earlier depth,
including depth zero. No consistency-of-laws field is requested. -/
theorem actual_matching_prefix_take (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (he : actualPrefixCode h q = Sum.inr (takePrefix h w.val)) (k : ℕ) (hk : k ≤ h) :
    actualPrefixCode k q = Sum.inr (takePrefix k w.val) :=
  actualPrefix_live_take h q (takePrefix h w.val) he k hk

end WP.V5.Brownian.BC.PrefixConsistency
