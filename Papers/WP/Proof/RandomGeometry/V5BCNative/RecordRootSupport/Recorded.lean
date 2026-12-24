import Papers.WP.Proof.RandomGeometry.V5BCNative.RecordRootSupport.ProbePatch
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstRecordExact.Forest

/-! OWN root record: real incoming-cut singleton and uncut root-head branches
stay distinct. The record is identified with the SAME native prior seed. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.RecordRootSupport
open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch TerminalPort
open RootPatchUniqueness P0UncutRoot P0RootProposal FirstCut CutGlobalSupport
open WP.V5.Brownian.BC.Geometry

def trivialRedRoot : RootBlobSeed := redRootSeed ⟨.nil,fun j => Fin.elim0 j⟩

theorem trivialRedRoot_actual (w : Spine 0) (hc : incomingCut w) :
    ActualRootPatch w trivialRedRoot := by
  have hnil (j : InteriorIndex trivialRedRoot.1) :
      (finitePatchInterior trivialRedRoot j).val=none := by
    rcases j with j | j
    · exact Empty.elim j
    · rfl
  refine ⟨rfl,?_,?_⟩
  · intro v
    rw [RootLeaf.root_blob_singleton (.inr w) hc]
    constructor
    · rintro rfl
      exact ⟨Sum.inr (),rfl⟩
    · rintro ⟨j,hj⟩
      exact Subtype.ext (hj.trans (hnil j))
  · intro j
    rcases j with j | j
    · exact Empty.elim j
    · refine ⟨rootVertex _,?_,?_,?_⟩ <;> rfl

/-- This is a literal algorithm on the same original Code, not a sampled
replacement or a result-law field. The nil branch is the actual cut root. -/
def recordedRootPatch (w : Spine 0) (i : ℕ) : RootBlobSeed :=
  if incomingCut w then trivialRedRoot else rootHeadSeed (probeTree w i)

theorem recordedRootPatch_actual (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0) :
    ActualRootPatch w (recordedRootPatch w i) := by
  unfold recordedRootPatch
  split
  · exact trivialRedRoot_actual w ‹incomingCut w›
  · exact probe_uncut_actualRootPatch w i hc ‹¬incomingCut w›

/-- The actual recorded root patch equals the precisely published native
whole-root seed. No candidate-support conclusion is assumed as a field. -/
theorem recordedRootPatch_eq_prior (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    recordedRootPatch w i=rootBlobSeed d :=
  actualRootPatch_unique w _ _ (recordedRootPatch_actual w i hc)
    (rootRepresents_actualRootPatch w d hd)

/-- At the real first CutPair the existing tau+2 record and complete saved
forest are used verbatim. No one-step stopping/Markov claim is made. -/
theorem first_record_patch_eq_prior (w : Spine 0) (i : ℕ)
    (hi : firstLiteralSpineCut w=(i : ℕ∞)) (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    recordedRootPatch w i=rootBlobSeed d ∧
    nativePrefixRecord (i+2) (takePrefix (i+2) w.val)=
      some (FirstRecordExact.parentFrame i (takePrefix (i+1) w.val),
        FirstRecordExact.residualContext i (takePrefix (i+2) w.val)) ∧
    (FirstRecordExact.parentFrame i (takePrefix (i+1) w.val)).address=spinePath w (i+1) := by
  have he := (CutLiteralSupport.earliestCutEvent_iff_literal_first w i).mpr hi
  have hc := (spineCutPair_iff w i).mpr he.2
  have hrecord := FirstRecordExact.actual_first_cut_record_forest w i hi
  exact ⟨recordedRootPatch_eq_prior w i hc d hd,hrecord.1,hrecord.2.1⟩

/-- The finite probe depth is not part of the resulting root decoration. -/
theorem recordedRootPatch_independent_cut (w : Spine 0) (i j : ℕ)
    (hi : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (hj : CutPair (.inr w) (spineVertex w j) (continuationPort (w.val j)) (spineVertex w (j+1)) 0) :
    recordedRootPatch w i=recordedRootPatch w j :=
  actualRootPatch_unique w _ _ (recordedRootPatch_actual w i hi) (recordedRootPatch_actual w j hj)

end WP.V5.Brownian.BC.RecordRootSupport
