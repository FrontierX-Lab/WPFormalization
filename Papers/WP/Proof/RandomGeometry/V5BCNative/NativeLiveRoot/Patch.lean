import Papers.WP.Proof.RandomGeometry.V5BCNative.RecordRootSupport.Recorded
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixConsistency.FullTruncation
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortFinite.Actual

/-! OWN finite incoming-red root patch, with the actual root-edge cut case
kept distinct from the adjacent cubic head and from the first spine cut. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.NativeLiveRoot
open Common FirstCut ComponentPruning TerminalPort TerminalPortFinite CutLiteralSupport
open RecordRootSupport RootPatchUniqueness P0UncutRoot
open WP.V5.Brownian.BC.Geometry VertexRoot

def finiteRootPatch (F : FiniteTree) : RootBlobSeed :=
  if incomingNonobtuse (decode F.1 F.2) then trivialRedRoot
  else rootHeadSeed (decode F.1 F.2)

/-- At the actual tau+2 prefix, compute the SAME original finite root
patch. The singleton incoming-cut case is not replaced by a head blob. -/
theorem actual_live_rootPatch_at_cut (q : MarkedFiniteTree) (w : Spine 0) (i : ℕ)
    (hp : Common.Followup.actualPrefixCode (i+2) q=Sum.inr (takePrefix (i+2) w.val))
    (hi : firstLiteralSpineCut w=(i : ℕ∞)) :
    finiteRootPatch ⟨q.1,q.2.1⟩=recordedRootPatch w i := by
  have hevent := (earliestCutEvent_iff_literal_first w i).mpr hi
  have hnum : continuationType (takePrefix (i+2) w.val ⟨i,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (takePrefix (i+2) w.val ⟨i+1,by omega⟩)+
        continuationType (takePrefix (i+2) w.val ⟨i+1,by omega⟩) := hevent.2
  obtain ⟨T,hT,_,_,_,hseed⟩ := actual_live_head_patch (i+2) q (takePrefix (i+2) w.val) hp
    ⟨i,by omega⟩ hnum
  have hin : incomingNonobtuse (decode q.1 q.2.1) ↔incomingCut w := by
    rw [hT]
    exact (FirstHalfFactor.graft_incoming (i+1) (takePrefix (i+2) w.val) T).trans
      (incomingCut_numeric w).symm
  unfold finiteRootPatch recordedRootPatch
  by_cases hc : incomingCut w
  · rw [ite_eq_left (hin.mpr hc),ite_eq_left hc]
  · rw [ite_eq_right (fun hh => hc (hin.mp hh)),ite_eq_right hc]
    exact hseed

/-- Matching any h>=tau+2 gives the literal shorter prefix of the SAME
marked tree. No consistency of laws or monotone sequence field is assumed. -/
theorem actual_live_rootPatch (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h) :
    finiteRootPatch ⟨q.1,q.2.1⟩=recordedRootPatch w i :=
  actual_live_rootPatch_at_cut q w i
    (PrefixConsistency.actual_matching_prefix_take h q w hp (i+2) hh) hi

end WP.V5.Brownian.BC.NativeLiveRoot
