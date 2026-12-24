import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSpineLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Trace
import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.FiniteTrace

/-! At a genuine black regeneration cut the signed label accumulated on
the retained angular patch is the original physical spine log-sine sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common WP.V5.Brownian.BC.Geometry ComponentPruning ComponentPatch TerminalPort
open TerminalPortIndex FirstRecordExact FixedCutProduct CodeCoordinates HeadBlob

/-- The genuine physical address of the marked black boundary leaf in
the original retained patch. -/
def actualBlackMutantPhysicalAddress (d : BlackMutantRootSeed) : List Bool :=
  (vertexAddress d.1.shape (embedLeaf d.1.shape d.2.2.val.val)).getD []

/-- The signed label increment to the selected original black child,
read along the retained patch's actual binary angular trace. -/
def actualBlackMutantPhysicalLabelIncrement (d : BlackMutantRootSeed) : ℝ :=
  let t : FiniteTree := ⟨d.1.shape, d.2.1⟩
  ((trace (.inl t) (actualBlackMutantPhysicalAddress d)).map Prod.snd).getD 0

theorem measurable_actualBlackMutantPhysicalLabelIncrement :
    Measurable actualBlackMutantPhysicalLabelIncrement := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let f (z : Coordinates p.shape × BlackOffspringPort p) : ℝ :=
    actualBlackMutantPhysicalLabelIncrement ⟨p, z⟩
  change Measurable f
  apply measurable_from_prod_countable_left
  intro j
  let a := (vertexAddress p.shape (embedLeaf p.shape j.val.val)).getD []
  have hc : Measurable (fun x : Coordinates p.shape => (.inl ⟨p.shape, x⟩ : Code)) :=
    measurable_inl.comp (WP.V5.BC.measurable_sigma_inclusion p.shape)
  exact (measurable_trace_label a).comp hc

private theorem traceFrom_extended_parentFrame (c : Code) (s : SpineStep)
    (b : BlackContext) (L : ℝ) :
    traceFrom c (.finite (skeleton ((extendFrame s b).fill .nil)), L)
        (extendFrame s b).address =
      traceFrom c (.finite (skeleton (b.fill .nil)), L + stepLabelIncrement s) b.address := by
  cases hb : s.1 <;>
    simp only [extendFrame, hb, Bool.false_eq_true, ite_false, ite_true, BlackContext.fill,
      BlackContext.address, skeleton, traceFrom, List.foldl_cons, nextState, Option.bind_some,
      Option.map_some]
  · rfl
  · rw [stepLabelIncrement, leftLabelIncrement, add_comm (finiteType s) (continuationType s)]

/-- The true left/right increments in the stopped parent frame give
the same signed sum as the original angular spine increment at each step. -/
theorem traceFrom_parentFrame_marked_cut (c : Code) (n : ℕ) (p : PrefixData (n + 1)) (L : ℝ) :
    traceFrom c (.finite (skeleton ((parentFrame n p).fill .nil)), L)
        (parentFrame n p).address =
      some (.finite .nil, L + ∑ j : Fin (n + 1), stepLabelIncrement (p j)) := by
  induction n generalizing L with
  | zero =>
    rw [parentFrame_zero, traceFrom_extended_parentFrame, Fin.sum_univ_one]
    rfl
  | succ n ih =>
    rw [parentFrame_succ, traceFrom_extended_parentFrame, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [add_assoc]

/-- The genuine cut marked in the original black-root seed has the
literal first-stop address, including the last crossed edge. -/
theorem actualBlackMutantPhysicalAddress_at_firstCut (q : CutRecord) :
    actualBlackMutantPhysicalAddress (blackMutantAtFirstCut q) = (parentFrame q.1 q.2).address := by
  have h := blackMutantAtFirstCut_address q
  unfold portAddress at h
  change (vertexAddress (blackMutantAtFirstCut q).1.shape
      (embedLeaf (blackMutantAtFirstCut q).1.shape (blackMutantAtFirstCut q).2.2.val.val)) =
      some (parentFrame q.1 q.2).address at h
  rw [actualBlackMutantPhysicalAddress, h]
  rfl

/-- The literal physical label in the actual size-biased retained
patch is the stopped sum of the original raw logarithmic increments. -/
theorem actualBlackMutantPhysicalLabelIncrement_at_firstCut (q : CutRecord) :
    actualBlackMutantPhysicalLabelIncrement (blackMutantAtFirstCut q) =
      ∑ j : Fin (q.1 + 1), stepLabelIncrement (q.2 j) := by
  let b := parentFrame q.1 q.2
  let t : FiniteTree :=
    ⟨(blackMutantAtFirstCut q).1.shape, (blackMutantAtFirstCut q).2.1⟩
  have ht : decode t.1 t.2 = skeleton (b.fill .nil) := candidate_decode_exact (b.fill .nil) false
  change ((trace (.inl t) (actualBlackMutantPhysicalAddress (blackMutantAtFirstCut q))).map
    Prod.snd).getD 0 = _
  rw [actualBlackMutantPhysicalAddress_at_firstCut]
  change ((traceFrom (.inl t) (.finite (decode t.1 t.2), 0) b.address).map Prod.snd).getD 0 = _
  rw [ht, traceFrom_parentFrame_marked_cut]
  simp

/-- For the actual first-cut readout of the unmodified physical spine,
the marked label agrees with its original FCLT label at that same cut. -/
theorem originalBlackKestenStep_label_eq_trajectoryLabel (ω : Trajectory) (n : ℕ)
    (h : ω ∈ earliestCutEvent n) :
    actualBlackMutantPhysicalLabelIncrement (originalBlackKestenStep ω).1.1 =
      trajectoryLabel ω (n + 1) := by
  rw [originalBlackKestenStep, originalFirstCutReadout_of_earliest ω n h]
  change actualBlackMutantPhysicalLabelIncrement
    (blackMutantAtFirstCut (recordMk n (takePrefix (n + 1) ω))) = _
  rw [actualBlackMutantPhysicalLabelIncrement_at_firstCut]
  exact Fin.sum_univ_eq_sum_range (fun j => stepLabelIncrement (ω j)) (n + 1)

/-- A literal physical crossing count is the length of the marked
original black child address. -/
theorem actualBlackMutantPhysicalEdgeLength_eq_address_length (d : BlackMutantRootSeed) :
    actualBlackMutantPhysicalEdgeLength d = (actualBlackMutantPhysicalAddress d).length := by
  unfold actualBlackMutantPhysicalEdgeLength actualBlackMutantPhysicalAddress
  cases h : d.2.2.val.val <;> rfl

theorem actualBlackMutantPhysicalEdgeLength_at_firstCut (q : CutRecord) :
    actualBlackMutantPhysicalEdgeLength (blackMutantAtFirstCut q) = q.1 + 1 := by
  rw [actualBlackMutantPhysicalEdgeLength_eq_address_length,
    actualBlackMutantPhysicalAddress_at_firstCut, parentFrame_address, List.length_ofFn]

private theorem exists_originalFirstCutReadout_record (ω : Trajectory) :
    ∃ n : ℕ, originalFirstCutReadout ω =
      (recordMk n (takePrefix (n + 1) ω), shiftBy (n + 1) ω) := by
  classical
  unfold originalFirstCutReadout
  split
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩

/-- The actual half-type cut erases exactly this number of physical
spine edges, and its marked signed label reads the original FCLT walk
at that same integer depth. -/
theorem originalBlackKestenStep_physical_length_and_label (ω : Trajectory) :
    let root := originalBlackKestenStep ω
    let length := actualBlackMutantPhysicalEdgeLength root.1.1
    root.2 = shiftBy length ω ∧
      actualBlackMutantPhysicalLabelIncrement root.1.1 = trajectoryLabel ω length := by
  obtain ⟨n, hn⟩ := exists_originalFirstCutReadout_record ω
  simp only [originalBlackKestenStep, hn, Prod.map_apply, id_eq]
  rw [actualBlackMutantPhysicalEdgeLength_at_firstCut]
  refine ⟨rfl, ?_⟩
  rw [actualBlackMutantPhysicalLabelIncrement_at_firstCut]
  exact Fin.sum_univ_eq_sum_range (fun j => stepLabelIncrement (ω j)) (n + 1)

private theorem trajectoryLabel_add_shiftBy (ω : Trajectory) (k l : ℕ) :
    trajectoryLabel ω (k + l) = trajectoryLabel ω k + trajectoryLabel (shiftBy k ω) l := by
  unfold trajectoryLabel
  rw [Finset.sum_range_add]
  simp only [shiftBy, Nat.add_comm]

/-- The accumulated physical length of the actual first black blocks. -/
def originalBlackKestenPrefixPhysicalLength :
    (n : ℕ) → OriginalBlackKestenPrefix n → ℕ
  | 0, _ => 0
  | n + 1, p => actualBlackMutantPhysicalEdgeLength p.1.1 +
      originalBlackKestenPrefixPhysicalLength n p.2

/-- The accumulated physical label of the actual first black blocks. -/
def originalBlackKestenPrefixPhysicalLabel :
    (n : ℕ) → OriginalBlackKestenPrefix n → ℝ
  | 0, _ => 0
  | n + 1, p => actualBlackMutantPhysicalLabelIncrement p.1.1 +
      originalBlackKestenPrefixPhysicalLabel n p.2

/-- At every actual regeneration index the independent decorated black
prefix reads the raw physical spine label at precisely the sum of its
own original block lengths. The remaining trajectory starts there. -/
theorem originalBlackKestenPrefix_physical_length_and_label (n : ℕ) (ω : Trajectory) :
    let out := originalBlackKestenPrefixReadout n ω
    let length := originalBlackKestenPrefixPhysicalLength n out.1
    out.2 = shiftBy length ω ∧
      originalBlackKestenPrefixPhysicalLabel n out.1 = trajectoryLabel ω length := by
  induction n generalizing ω with
  | zero =>
    exact ⟨rfl, by simp [originalBlackKestenPrefixPhysicalLength,
      originalBlackKestenPrefixPhysicalLabel, trajectoryLabel]⟩
  | succ n ih =>
    let r := originalBlackKestenStep ω
    let out := originalBlackKestenPrefixReadout n r.2
    let k := actualBlackMutantPhysicalEdgeLength r.1.1
    let l := originalBlackKestenPrefixPhysicalLength n out.1
    have hr : r.2 = shiftBy k ω ∧
        actualBlackMutantPhysicalLabelIncrement r.1.1 = trajectoryLabel ω k :=
      originalBlackKestenStep_physical_length_and_label ω
    have htail : out.2 = shiftBy l r.2 ∧
        originalBlackKestenPrefixPhysicalLabel n out.1 = trajectoryLabel r.2 l := ih r.2
    refine ⟨?_, ?_⟩
    · change out.2 = shiftBy (k + l) ω
      rw [htail.1, hr.1]
      funext j
      simp only [shiftBy, add_assoc, add_comm l k]
    · change actualBlackMutantPhysicalLabelIncrement r.1.1 +
        originalBlackKestenPrefixPhysicalLabel n out.1 = trajectoryLabel ω (k + l)
      rw [htail.2, hr.1, hr.2, trajectoryLabel_add_shiftBy]

end WP.V5.Brownian.BC.OrdinaryOffspring
