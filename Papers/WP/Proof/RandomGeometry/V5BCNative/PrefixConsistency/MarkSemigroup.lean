import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixConsistency.ContextCompose
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace WP.V5.Brownian.BC.PrefixConsistency
open Common
universe u

/-- Read h steps of the original algorithm, then k more steps of its SAME
retained marked terminal tree. This identity includes every cemetery case. -/
theorem markedPrefix_add {α : Type u} (h k : ℕ) (t : BinaryTree α) (j : Fin t.numLeaves) :
    WP.V5.BC.markedPrefix (h+k) t j =
      (WP.V5.BC.markedPrefix h t j).bind (fun q =>
        (WP.V5.BC.markedPrefix k q.2.1 q.2.2).map (fun r => (contextCompose q.1 r.1,r.2))) := by
  induction h generalizing t with
  | zero => simp [WP.V5.BC.markedPrefix,contextCompose_hole]
  | succ h ih =>
    cases t with
    | nil =>
      rw [show h+1+k = (h+k)+1 by omega]
      rfl
    | node a l r =>
      have hadd : h+1+k = (h+k)+1 := by omega
      rw [hadd]
      simp only [WP.V5.BC.markedPrefix]
      split_ifs with hj
      · rw [ih]
        cases he : WP.V5.BC.markedPrefix h l ⟨j.val,hj⟩ with
        | none => rfl
        | some q =>
          simp only [Option.bind_some,Option.map_some]
          cases hd : WP.V5.BC.markedPrefix k q.2.1 q.2.2 <;> rfl
      · rw [ih]
        cases he : WP.V5.BC.markedPrefix h r ⟨j.val-l.numLeaves,by
          have := j.isLt;simp only [BinaryTree.numLeaves] at this;omega⟩ with
        | none => rfl
        | some q =>
          simp only [Option.bind_some,Option.map_some]
          cases hd : WP.V5.BC.markedPrefix k q.2.1 q.2.2 <;> rfl

theorem markedPrefix_live_mono {α : Type u} (h k : ℕ) (hk : k ≤ h)
    (t : BinaryTree α) (j : Fin t.numLeaves)
    (hlive : WP.V5.BC.markedPrefix h t j ≠ none) :
    WP.V5.BC.markedPrefix k t j ≠ none := by
  have he := markedPrefix_add k (h-k) t j
  rw [Nat.add_sub_of_le hk] at he
  intro hdead
  rw [hdead] at he
  exact hlive he

theorem markedPrefix_dead_mono {α : Type u} (h k : ℕ) (hk : k ≤ h)
    (t : BinaryTree α) (j : Fin t.numLeaves)
    (hdead : WP.V5.BC.markedPrefix k t j = none) :
    WP.V5.BC.markedPrefix h t j = none := by
  by_contra hlive
  exact markedPrefix_live_mono h k hk t j hlive hdead

/-- Two surviving original prefixes share exactly the original terminal
mark and literal composed context, rather than a fresh resampling. -/
theorem markedPrefix_live_factor {α : Type u} (h k : ℕ) (hk : k ≤ h)
    (t : BinaryTree α) (j : Fin t.numLeaves) (c : WP.V5.BC.PrefixContext α)
    (r : WP.V5.BC.MarkedTree α) (hr : WP.V5.BC.markedPrefix h t j = some (c,r)) :
    ∃ (a b : WP.V5.BC.PrefixContext α) (s : WP.V5.BC.MarkedTree α),
      WP.V5.BC.markedPrefix k t j = some (a,s) ∧
      WP.V5.BC.markedPrefix (h-k) s.1 s.2 = some (b,r) ∧
      c = contextCompose a b ∧ a.depth = k ∧ b.depth = h-k := by
  have he := markedPrefix_add k (h-k) t j
  rw [Nat.add_sub_of_le hk,hr] at he
  obtain ⟨⟨a,s⟩,ha,hh⟩ := Option.bind_eq_some_iff.mp he.symm
  obtain ⟨⟨b,r'⟩,hb,hh'⟩ := Option.map_eq_some_iff.mp hh
  have hc : contextCompose a b = c := (Prod.mk.inj hh').1
  have hrr : r' = r := (Prod.mk.inj hh').2
  subst r'
  exact ⟨a,b,s,ha,hb,hc.symm,
    (WP.V5.BC.markedPrefix_spec k t j a s ha).1.symm,
    (WP.V5.BC.markedPrefix_spec (h-k) s.1 s.2 b r hb).1.symm⟩

end WP.V5.Brownian.BC.PrefixConsistency
