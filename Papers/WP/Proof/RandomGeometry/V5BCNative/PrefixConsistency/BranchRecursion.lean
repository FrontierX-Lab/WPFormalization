import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixConsistency.CellSteps
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace WP.V5.Brownian.BC.PrefixConsistency
open Common Common.Followup FirstCut

def prependStep (h : ℕ) (s : SpineStep) : FullPrefixCarrier h → FullPrefixCarrier (h+1) :=
  Sum.elim (fun _ => .inl ()) (fun p => .inr (Fin.cons s p))

def leftStep (l r : Shape) (x : Coordinates (.node () l r)) : SpineStep :=
  let q := WP.V5.BC.splitBranch l r x
  (true,((q.1.2,q.1.1),⟨r,q.2.2⟩))

def rightStep (l r : Shape) (x : Coordinates (.node () l r)) : SpineStep :=
  let q := WP.V5.BC.splitBranch l r x
  (false,((q.1.1,q.1.2),⟨l,q.2.1⟩))

theorem actualPrefix_node_left (h : ℕ) (l r : Shape) (x : Coordinates (.node () l r))
    (j : Fin l.numLeaves) :
    actualPrefixCode (h+1) ⟨.node () l r,(x,Fin.castAdd r.numLeaves j)⟩ =
      prependStep h (leftStep l r x)
        (actualPrefixCode h ⟨l,((WP.V5.BC.splitBranch l r x).2.1,j)⟩) := by
  classical
  cases he : WP.V5.BC.markedPrefix h l j with
  | none =>
    have hl := (actualPrefix_cemetery_iff h ⟨l,((WP.V5.BC.splitBranch l r x).2.1,j)⟩).mpr he
    have hp : WP.V5.BC.markedPrefix (h+1) (.node () l r) (Fin.castAdd r.numLeaves j) = none := by
      simpa only [WP.V5.BC.markedPrefix,Fin.val_castAdd,dite_eq_left j.isLt,Option.map_none] using congrArg
        (Option.map (fun q : WP.V5.BC.PrefixContext Unit × WP.V5.BC.MarkedTree Unit =>
          (WP.V5.BC.PrefixContext.left () r q.1,q.2))) he
    rw [(actualPrefix_cemetery_iff _ _).mpr hp,hl]
    rfl
  | some cr =>
    rcases cr with ⟨c,t⟩
    obtain ⟨hh,hs,hj⟩ := WP.V5.BC.markedPrefix_spec h l j c t he
    subst h
    subst l
    have hc : j = c.embedTip t.1 t.2 := Fin.ext hj
    have hg : Fin.castAdd r.numLeaves j = (WP.V5.BC.PrefixContext.left () r c).embedTip t.1 t.2 :=
      Fin.ext hj
    rw [hg]
    have hp := actual_decomposition_prefixCode (.left () r c) t.1 x t.2
    change actualPrefixCode (c.depth+1)
      ⟨.node () (c.plug t.1) r,(x,(WP.V5.BC.PrefixContext.left () r c).embedTip t.1 t.2)⟩ =
        Sum.inr (cellSteps (.left () r c) t.1 x) at hp
    rw [hp,hc,actual_decomposition_prefixCode]
    exact congrArg Sum.inr (cellSteps_left r c t.1 x)

theorem actualPrefix_node_right (h : ℕ) (l r : Shape) (x : Coordinates (.node () l r))
    (j : Fin r.numLeaves) :
    actualPrefixCode (h+1) ⟨.node () l r,(x,Fin.natAdd l.numLeaves j)⟩ =
      prependStep h (rightStep l r x)
        (actualPrefixCode h ⟨r,((WP.V5.BC.splitBranch l r x).2.2,j)⟩) := by
  classical
  cases he : WP.V5.BC.markedPrefix h r j with
  | none =>
    have hr := (actualPrefix_cemetery_iff h ⟨r,((WP.V5.BC.splitBranch l r x).2.2,j)⟩).mpr he
    have hp : WP.V5.BC.markedPrefix (h+1) (.node () l r) (Fin.natAdd l.numLeaves j) = none := by
      simp only [WP.V5.BC.markedPrefix,Fin.val_natAdd]
      rw [dite_eq_right (by omega)]
      have hj : (⟨l.numLeaves+j.val-l.numLeaves,by omega⟩ : Fin r.numLeaves) = j := by
        apply Fin.ext
        simp
      rw [hj,he]
      rfl
    rw [(actualPrefix_cemetery_iff _ _).mpr hp,hr]
    rfl
  | some cr =>
    rcases cr with ⟨c,t⟩
    obtain ⟨hh,hs,hj⟩ := WP.V5.BC.markedPrefix_spec h r j c t he
    subst h
    subst r
    have hc : j = c.embedTip t.1 t.2 := Fin.ext hj
    have hg : Fin.natAdd l.numLeaves j = (WP.V5.BC.PrefixContext.right () l c).embedTip t.1 t.2 := by
      apply Fin.ext
      simp only [Fin.val_natAdd,WP.V5.BC.PrefixContext.embedTip_val,WP.V5.BC.PrefixContext.offset]
      omega
    rw [hg]
    have hp := actual_decomposition_prefixCode (.right () l c) t.1 x t.2
    change actualPrefixCode (c.depth+1)
      ⟨.node () l (c.plug t.1),(x,(WP.V5.BC.PrefixContext.right () l c).embedTip t.1 t.2)⟩ =
        Sum.inr (cellSteps (.right () l c) t.1 x) at hp
    rw [hp,hc,actual_decomposition_prefixCode]
    exact congrArg Sum.inr (cellSteps_right l c t.1 x)

end WP.V5.Brownian.BC.PrefixConsistency
