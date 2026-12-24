import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixConsistency.LiveTruncation
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace WP.V5.Brownian.BC.PrefixConsistency
open Common Common.Followup FirstCut

/-- The actual split coordinates of the same retained marked context. -/
def cellSteps (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) : PrefixData c.depth :=
  unpackPrefix c (WP.V5.BC.splitContext c t x).1

theorem splitContext_left_branch (s : Shape) (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates ((WP.V5.BC.PrefixContext.left () s c).plug t)) :
    WP.V5.BC.splitBranch (c.plug .nil) s (WP.V5.BC.splitContext (.left () s c) t x).1 =
      ((WP.V5.BC.splitBranch (c.plug t) s x).1,
        (WP.V5.BC.splitContext c t (WP.V5.BC.splitBranch (c.plug t) s x).2.1).1,
        (WP.V5.BC.splitBranch (c.plug t) s x).2.2) := by
  let q := WP.V5.BC.splitBranch (c.plug t) s x
  let z := WP.V5.BC.splitContext c t q.2.1
  change WP.V5.BC.splitBranch (c.plug .nil) s
    ((WP.V5.BC.splitBranch (c.plug .nil) s).symm (q.1,z.1,q.2.2)) = _
  exact (WP.V5.BC.splitBranch (c.plug .nil) s).apply_symm_apply _

theorem splitContext_right_branch (s : Shape) (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates ((WP.V5.BC.PrefixContext.right () s c).plug t)) :
    WP.V5.BC.splitBranch s (c.plug .nil) (WP.V5.BC.splitContext (.right () s c) t x).1 =
      ((WP.V5.BC.splitBranch s (c.plug t) x).1,
        (WP.V5.BC.splitBranch s (c.plug t) x).2.1,
        (WP.V5.BC.splitContext c t (WP.V5.BC.splitBranch s (c.plug t) x).2.2).1) := by
  let q := WP.V5.BC.splitBranch s (c.plug t) x
  let z := WP.V5.BC.splitContext c t q.2.2
  change WP.V5.BC.splitBranch s (c.plug .nil)
    ((WP.V5.BC.splitBranch s (c.plug .nil)).symm (q.1,q.2.1,z.1)) = _
  exact (WP.V5.BC.splitBranch s (c.plug .nil)).apply_symm_apply _

theorem cellSteps_left (s : Shape) (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates ((WP.V5.BC.PrefixContext.left () s c).plug t)) :
    cellSteps (.left () s c) t x =
      Fin.cons (true,(((WP.V5.BC.splitBranch (c.plug t) s x).1.2,
          (WP.V5.BC.splitBranch (c.plug t) s x).1.1),
        ⟨s,(WP.V5.BC.splitBranch (c.plug t) s x).2.2⟩))
        (cellSteps c t (WP.V5.BC.splitBranch (c.plug t) s x).2.1) := by
  simp only [cellSteps,unpackPrefix,splitContext_left_branch]
  rfl

theorem cellSteps_right (s : Shape) (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates ((WP.V5.BC.PrefixContext.right () s c).plug t)) :
    cellSteps (.right () s c) t x =
      Fin.cons (false,(((WP.V5.BC.splitBranch s (c.plug t) x).1.1,
          (WP.V5.BC.splitBranch s (c.plug t) x).1.2),
        ⟨s,(WP.V5.BC.splitBranch s (c.plug t) x).2.1⟩))
        (cellSteps c t (WP.V5.BC.splitBranch s (c.plug t) x).2.2) := by
  simp only [cellSteps,unpackPrefix,splitContext_right_branch]
  rfl

end WP.V5.Brownian.BC.PrefixConsistency
