import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixConsistency.MarkSemigroup
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace WP.V5.Brownian.BC.PrefixConsistency
open Common Common.Followup FirstCut

theorem actualPrefix_cemetery_iff (h : ℕ) (q : MarkedFiniteTree) :
    actualPrefixCode h q = Sum.inl () ↔ WP.V5.BC.markedPrefix h q.1 q.2.2 = none := by
  classical
  unfold actualPrefixCode liftPrefixCoordinates WP.V5.BC.fullPrefixCode WP.V5.BC.prefixCode
  split_ifs with hd <;> simp_all

theorem actualPrefix_live_iff (h : ℕ) (q : MarkedFiniteTree) :
    (∃ p : PrefixData h, actualPrefixCode h q = Sum.inr p) ↔
      WP.V5.BC.markedPrefix h q.1 q.2.2 ≠ none := by
  have hh : (∃ p : PrefixData h, actualPrefixCode h q = Sum.inr p) ↔
      actualPrefixCode h q ≠ Sum.inl () := by
    cases actualPrefixCode h q <;> simp
  rw [hh]
  exact not_congr (actualPrefix_cemetery_iff h q)

theorem actualPrefix_live_mono (h k : ℕ) (hk : k ≤ h) (q : MarkedFiniteTree)
    (p : PrefixData h) (hp : actualPrefixCode h q = Sum.inr p) :
    ∃ p' : PrefixData k, actualPrefixCode k q = Sum.inr p' := by
  apply (actualPrefix_live_iff k q).mpr
  apply markedPrefix_live_mono h k hk
  exact (actualPrefix_live_iff h q).mp ⟨p,hp⟩

theorem actualPrefix_cemetery_mono (h k : ℕ) (hk : k ≤ h) (q : MarkedFiniteTree)
    (hp : actualPrefixCode k q = Sum.inl ()) : actualPrefixCode h q = Sum.inl () := by
  apply (actualPrefix_cemetery_iff h q).mpr
  exact markedPrefix_dead_mono h k hk q.1 q.2.2 ((actualPrefix_cemetery_iff k q).mp hp)

/-- Any specified successful ORIGINAL algorithm decomposition gives its
literal ordered full-side-tree coordinates. The terminal mark is retained. -/
theorem actualPrefix_of_markedPrefix (s : Shape) (x : Coordinates s) (j : Fin s.numLeaves)
    (h : ℕ) (c : WP.V5.BC.PrefixContext Unit) (r : WP.V5.BC.MarkedTree Unit)
    (hc : WP.V5.BC.markedPrefix h s j = some (c,r)) :
    ∃ (hs : s = c.plug r.1) (hd : c.depth = h),
      actualPrefixCode h ⟨s,(x,j)⟩ = Sum.inr
        (fun i => unpackPrefix c (WP.V5.BC.splitContext c r.1
          (WP.V5.BC.coordinateTransport hs x)).1 ⟨i.val,by rw [hd];exact i.isLt⟩) := by
  obtain ⟨hh,hs,hj⟩ := WP.V5.BC.markedPrefix_spec h s j c r hc
  refine ⟨hs,hh.symm,?_⟩
  subst h
  subst s
  have he : j = c.embedTip r.1 r.2 := by
    apply Fin.ext
    exact hj
  rw [he,actual_decomposition_prefixCode]
  rfl

/-- Every later live prefix has an earlier live prefix on the SAME original
marked finite tree. The shape contexts compose with the SAME residual mark;
no independent child or new process law is inserted. -/
theorem actual_live_prefix_context_factor (h k : ℕ) (hk : k ≤ h)
    (q : MarkedFiniteTree) (p : PrefixData h) (hp : actualPrefixCode h q = Sum.inr p) :
    ∃ (a b : WP.V5.BC.PrefixContext Unit) (s r : WP.V5.BC.MarkedTree Unit),
      WP.V5.BC.markedPrefix k q.1 q.2.2 = some (a,s) ∧
      WP.V5.BC.markedPrefix (h-k) s.1 s.2 = some (b,r) ∧
      WP.V5.BC.markedPrefix h q.1 q.2.2 = some (contextCompose a b,r) ∧
      a.depth = k ∧ b.depth = h-k ∧
      ∃ p' : PrefixData k, actualPrefixCode k q = Sum.inr p' := by
  have hl := (actualPrefix_live_iff h q).mp ⟨p,hp⟩
  cases he : WP.V5.BC.markedPrefix h q.1 q.2.2 with
  | none => exact False.elim (hl he)
  | some cr =>
    rcases cr with ⟨c,r⟩
    obtain ⟨a,b,s,ha,hb,hc,hd₁,hd₂⟩ := markedPrefix_live_factor h k hk q.1 q.2.2 c r he
    refine ⟨a,b,s,r,ha,hb,?_,hd₁,hd₂,actualPrefix_live_mono h k hk q p hp⟩
    exact congrArg some (congrArg (fun ctx => (ctx,r)) hc)

end WP.V5.Brownian.BC.PrefixConsistency
