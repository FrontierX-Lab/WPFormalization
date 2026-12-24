import Papers.WP.Proof.RandomGeometry.V5BCNative.RecordRootSupport.Recorded

/-! OWN observation of EVERY actual black-port child, retaining the entire
finite child or infinite suffix. It is not asserted to be prefix measurable:
the selected infinite suffix is read from the original complete Code. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.RecordRootSupport
open FirstCut Common TerminalPort VertexRoot CyclicReroot ComponentPruning RootPatchUniqueness P0RootProposal
open WP.V5.Brownian.BC.Geometry

abbrev RawRootChild := FiniteTree ⊕ Trajectory
abbrev RootForestObservation := Σ d : RootBlobSeed, BlackPort d.1 → Option RawRootChild

def observedStub (d : RootBlobSeed) (j : BlackPort d.1) : Vertex (finitePatchCode d) :=
  vertexIndexEquiv ⟨d.1.shape,d.2⟩ (vertexPartitionEquiv d.1.shape (Sum.inr j.val))

/-- Read the literal original trace. No source-law field, survivor choice,
π/2 retyping or arbitrary substitute child is introduced. -/
def readRootChild (w : Spine 0) (d : RootBlobSeed) (j : BlackPort d.1) : Option RawRootChild :=
  match (observedStub d j).val with
  | none => none
  | some path =>
    match trace (.inr w) path with
    | none => none
    | some (.finite t,_) => some (.inl (packAngleTree t))
    | some (.spine m,_) => some (.inr (fun n => w.val (m+n)))

/-- The cut incoming-root singleton keeps the WHOLE original infinite
child, including step zero; the later first-spine-cut index is irrelevant. -/
theorem readRootChild_singleton (w : Spine 0) (j : BlackPort trivialRedRoot.1) :
    readRootChild w trivialRedRoot j=some (.inr w.val) := by
  rcases j with ⟨j,hj⟩
  rcases j with j | j
  · cases j
    exact False.elim (hj rfl)
  · cases j
    change some (Sum.inr (fun n => w.val (0+n)))=some (.inr w.val)
    simp only [Nat.zero_add]

def recordedRootForest (w : Spine 0) (i : ℕ) : RootForestObservation :=
  ⟨recordedRootPatch w i,readRootChild w (recordedRootPatch w i)⟩

def priorChildObservation (d : RootInfiniteSeed) (j : BlackPort d.1) : Option RawRootChild :=
  if h : j=d.2.2.1 then some (.inr d.2.2.2.2.val)
  else some (.inl (d.2.2.2.1 ⟨j,h⟩))

def priorRootForest (d : RootInfiniteSeed) : RootForestObservation :=
  ⟨⟨d.1,d.2.1⟩,priorChildObservation d⟩

/-- The prior support relation is checked against the actual original
trace, with all ports and whole finite children/infinite trajectories. -/
theorem readRootChild_eq_prior (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (j : BlackPort d.1) :
    readRootChild w (rootBlobSeed d) j=priorChildObservation d j := by
  obtain ⟨path,L,hpath,_,hc⟩ := hd.2.2.2.2.2 j
  change (observedStub (rootBlobSeed d) j).val=some path at hpath
  unfold priorChildObservation
  by_cases h : j=d.2.2.1
  · simp only [dite_eq_left h] at hc
    obtain ⟨m,hm,hs⟩ := hc
    simp only [readRootChild,hpath,hm]
    rw [dite_eq_left h]
    congr 2
    funext n
    exact (hs n).symm
  · simp only [dite_eq_right h] at hc
    obtain ⟨t,ht,hpack⟩ := hc
    simp only [readRootChild,hpath,ht]
    rw [dite_eq_right h,hpack]

/-- WHOLE recorded angular patch and actual child observations agree.
This is a deterministic deduction, not an extra prior law premise. -/
theorem recordedRootForest_eq_prior (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (FirstCut.spineVertex w i)
      (continuationPort (w.val i)) (FirstCut.spineVertex w (i+1)) 0)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    recordedRootForest w i=priorRootForest d := by
  have hp := recordedRootPatch_eq_prior w i hc d hd
  unfold recordedRootForest priorRootForest
  change (⟨recordedRootPatch w i,readRootChild w (recordedRootPatch w i)⟩ : RootForestObservation)=
    ⟨rootBlobSeed d,fun j => priorChildObservation d j⟩
  rw [hp]
  congr 1
  funext j
  exact readRootChild_eq_prior w d hd j

end WP.V5.Brownian.BC.RecordRootSupport
