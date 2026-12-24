import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPort.Prefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.RootHeadDefinitions

/-! The SAME existing head patch and its coordinates factor through the
coloured frame. The original red root flag is fixed independently of the
arbitrary terminal. These are deterministic identities, not a head law. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.TerminalPort
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalStability
open VertexRoot ComponentPatch

/-- The original skeleton coordinates and first retained red position,
kept together to preserve their dependent shape exactly. -/
def cropData (c : CroppedTree) : Σ s : Shape, Coordinates s × Option (LeafNodeIndex s) :=
  ⟨(skeletonCell c).1,(skeletonCell c).2,firstRed c⟩

def joinCropData (ab : ℝ×ℝ)
    (L R : Σ s : Shape, Coordinates s × Option (LeafNodeIndex s)) :
    Σ s : Shape, Coordinates s × Option (LeafNodeIndex s) :=
  ⟨.node () L.1 R.1,(WP.V5.BC.splitBranch L.1 R.1).symm (ab,L.2.1,R.2.1),
    match L.2.2 with
    | some i => some (Sum.inl i)
    | none => R.2.2.map Sum.inr⟩

theorem cropData_cubic (ab : ℝ×ℝ) (l r : CroppedTree) :
    cropData (.cubic ab l r)=joinCropData ab (cropData l) (cropData r) := by
  unfold cropData joinCropData
  refine Sigma.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    refine Prod.ext ?_ ?_
    · rfl
    · cases he : firstRed l <;> simp only [firstRed] at he ⊢ <;> rw [he] <;> rfl

theorem cropData_eraseBlack (c : CroppedTree) : cropData (eraseBlack c)=cropData c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr =>
    change cropData (.cubic ab (eraseBlack l) (eraseBlack r))=_
    rw [cropData_cubic,cropData_cubic,hl,hr]

def candidateSeed (c : CroppedTree) (incomingRed : Bool) :
    Σ p : PatchShape, Coordinates p.shape :=
  ⟨candidatePatch c incomingRed,candidateAngles c incomingRed⟩

def seedOfCropData (incomingRed : Bool)
    (d : Σ s : Shape, Coordinates s × Option (LeafNodeIndex s)) :
    Σ p : PatchShape, Coordinates p.shape :=
  ⟨⟨d.1,if incomingRed then some (Sum.inl ()) else d.2.2.map Sum.inr⟩,d.2.1⟩

theorem candidateSeed_eraseBlack (c : CroppedTree) (incomingRed : Bool) :
    candidateSeed (eraseBlack c) incomingRed=candidateSeed c incomingRed :=
  congrArg (seedOfCropData incomingRed) (cropData_eraseBlack c)

theorem observed_candidateSeed_stable (c : Context) (u v : AngleTree)
    (hc : ObservedCut c u) (incomingRed : Bool) :
    candidateSeed (crop (c.plug u)) incomingRed=candidateSeed (crop (c.plug v)) incomingRed := by
  calc
    _=candidateSeed (eraseBlack (crop (c.plug u))) incomingRed :=
      (candidateSeed_eraseBlack _ incomingRed).symm
    _=candidateSeed (eraseBlack (crop (c.plug v))) incomingRed :=
      congrArg (fun q => candidateSeed q incomingRed) (observed_coloured_crop_stable c u v hc)
    _=_ := candidateSeed_eraseBlack _ incomingRed

def rootHeadSeed (t : AngleTree) : Σ p : PatchShape, Coordinates p.shape :=
  ⟨rootHeadPatch t,rootHeadAngles t⟩

/-- Full original patch, optional actual red leaf, all angles, and retained
root convention agree. No positivity or equality of terminal sizes is needed. -/
theorem actual_prefix_rootHeadSeed_stable (h : ℕ) (p : PrefixData h) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩))
    (u v : AngleTree) :
    rootHeadSeed ((actualContext h p).plug u)=rootHeadSeed ((actualContext h p).plug v) := by
  have hh : h≠0 := by have := i.isLt; omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
  have hi : rootHeadIncomingRed ((actualContext (m+1) p).plug u)=
      rootHeadIncomingRed ((actualContext (m+1) p).plug v) := by
    unfold rootHeadIncomingRed
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using not_congr (actual_prefix_incoming_stable m p u v)
  change candidateSeed (crop ((actualContext (m+1) p).plug u))
    (rootHeadIncomingRed ((actualContext (m+1) p).plug u))=_
  rw [hi]
  exact observed_candidateSeed_stable _ u v (actual_prefix_observedCut _ p i u hc) _

end WP.V5.Brownian.BC.TerminalPort
