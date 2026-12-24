import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.ParentFrame
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.PatchRules
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.MeasurableCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.RNCap

/-! The stopped ordinary black root lies in the same admissible angular cell
as the ordinary cut-root law. The condition on its incoming port is supplied
by the original strict half-type trajectory. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open MeasureTheory Set
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.Geometry Common
open VertexRoot hiding halfType
open ComponentPruning ComponentPatch ComponentCuts CyclicReroot
open FirstCut FirstHalfFactor FirstRecordExact TerminalStability TerminalPort FixedCutProduct

private abbrev StrictTree (θ : ℝ) (t : AngleTree) :=
  StrictAdmissible θ (packAngleTree t).1 (packAngleTree t).2

private theorem strictTree_bounds {θ : ℝ} {t : AngleTree} (h : StrictTree θ t) :
    0 ≤ θ ∧ θ < Real.pi := by
  cases t
  · exact h
  · exact ⟨h.1, h.2.1⟩

private theorem strictTree_node {θ : ℝ} {ab : ℝ × ℝ} {l r : AngleTree} :
    StrictTree θ (.node ab l r) ↔
      0 ≤ θ ∧ θ < Real.pi ∧ 0 < ab.1 ∧ 0 < ab.2 ∧ θ < ab.1 + ab.2 ∧
        ab.1 + ab.2 < Real.pi ∧ StrictTree ab.1 l ∧ StrictTree ab.2 r := by
  let L := packAngleTree l
  let R := packAngleTree r
  let x := (WP.V5.BC.splitBranch L.1 R.1).symm (ab,L.2,R.2)
  let angles := firstAngles L.1 R.1 x
  change (0 ≤ θ ∧ θ < Real.pi ∧ 0 < angles.1 ∧ 0 < angles.2 ∧ θ < angles.1 + angles.2 ∧
    angles.1 + angles.2 < Real.pi ∧
    StrictAdmissible angles.1 L.1 (leftCoordinates L.1 R.1 x) ∧
    StrictAdmissible angles.2 R.1 (rightCoordinates L.1 R.1 x)) ↔ _
  dsimp only [angles,x]
  rw [packed_first, packed_left, packed_right]

private theorem strictTree_skeleton_crop {θ : ℝ} (t : AngleTree) (h : StrictTree θ t) :
    StrictTree θ (skeleton (crop t)) := by
  classical
  induction t generalizing θ with
  | nil => exact h
  | node ab l r hl hr =>
    obtain ⟨hθ, hπ, ha, hb, hsum, hmax, hL, hR⟩ := strictTree_node.mp h
    change StrictTree θ (.node ab
      (skeleton (if cutAt ab.1 l then .blackLeaf l else crop l))
      (skeleton (if cutAt ab.2 r then .blackLeaf r else crop r)))
    apply strictTree_node.mpr
    refine ⟨hθ, hπ, ha, hb, hsum, hmax, ?_, ?_⟩
    · split_ifs
      · exact strictTree_bounds hL
      · exact hl hL
    · split_ifs
      · exact strictTree_bounds hR
      · exact hr hR

private theorem strictTree_graft_nil (h : ℕ) {θ : ℝ} (hθ : θ ∈ Ico 0 Real.pi)
    (w : Spine θ) : StrictTree θ (graftPrefix h (takePrefix h w.val) .nil) := by
  induction h generalizing θ with
  | zero => exact hθ
  | succ h ih =>
    let s : SpineStep := w.val 0
    have hw : ValidStep θ s := w.property 0
    let w' := GrowingPrefixRN.shiftSpine w
    have h' : StrictTree (continuationType s) (graftPrefix h (takePrefix h w'.val) .nil) :=
      ih (GrowingPrefixRN.valid_step_continuation w) w'
    have hs : StrictTree (finiteType s) (decode (sideTree s).1 (sideTree s).2) := by
      exact (congrArg (fun t : FiniteTree => StrictAdmissible (finiteType s) t.1 t.2)
        (pack_decode (sideTree s).1 (sideTree s).2)).mpr hw.2.2.2.2
    rw [graftPrefix_succ]
    change StrictTree θ (if s.1 then
      .node (spineAngles s) (graftPrefix h (takePrefix h w'.val) .nil) (decode (sideTree s).1 (sideTree s).2)
      else .node (spineAngles s) (decode (sideTree s).1 (sideTree s).2)
        (graftPrefix h (takePrefix h w'.val) .nil))
    cases hb : s.1
    · simp only [Bool.false_eq_true,ite_false]
      rw [show spineAngles s = (finiteType s,continuationType s) by simp [spineAngles,hb]]
      exact strictTree_node.mpr ⟨hθ.1,hθ.2,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hs,h'⟩
    · simp only [ite_true]
      rw [show spineAngles s = (continuationType s,finiteType s) by simp [spineAngles,hb]]
      exact strictTree_node.mpr
        ⟨hθ.1,hθ.2,hw.2.1,hw.1,by linarith [hw.2.2.1],by linarith [hw.2.2.2.1],h',hs⟩

private theorem crop_graft_parentFrame (i : ℕ) (p : PrefixData (i+1))
    (h₁ : NoEarlierCut i p) (h₂ : continuationType (p (Fin.last i)) ≤ Real.pi/2) :
    crop (graftPrefix (i+1) p .nil) = (parentFrame i p).fill .nil := by
  classical
  induction i with
  | zero =>
    rw [graftPrefix_succ, parentFrame_zero]
    have hc : cutAt (continuationType (p 0)) .nil := ⟨h₂, trivial⟩
    cases hb : (p 0).1 <;> simp [extendFrame, hb, graftPrefix_zero, spineAngles, crop, hc,
      siblingCrop, BlackContext.fill]
  | succ i ih =>
    let tail : PrefixData (i+1) := fun j => p j.succ
    have hTail : NoEarlierCut i tail := fun j hj => h₁ (j+1) (by omega)
    have hLast : continuationType (tail (Fin.last i)) ≤ Real.pi/2 := h₂
    have hNo : ¬cutAt (continuationType (p 0)) (graftPrefix (i+1) tail .nil) := by
      intro hCut
      exact h₁ 0 (by omega) ⟨hCut.1, (graft_incoming i tail .nil).mp hCut.2⟩
    rw [graftPrefix_succ, parentFrame_succ]
    cases hb : (p 0).1
    · simp only [hb,Bool.false_eq_true,ite_false,spineAngles,extendFrame]
      change CroppedTree.cubic _ (siblingCrop (p 0))
        (if cutAt (continuationType (p 0)) (graftPrefix (i+1) tail .nil) then
          .blackLeaf (graftPrefix (i+1) tail .nil) else crop (graftPrefix (i+1) tail .nil)) = _
      rw [ite_eq_right hNo, ih tail hTail hLast]
      rfl
    · simp only [hb,ite_true,spineAngles,extendFrame]
      change CroppedTree.cubic _
        (if cutAt (continuationType (p 0)) (graftPrefix (i+1) tail .nil) then
          .blackLeaf (graftPrefix (i+1) tail .nil) else crop (graftPrefix (i+1) tail .nil))
        (siblingCrop (p 0)) = _
      rw [ite_eq_right hNo, ih tail hTail hLast]
      rfl


/-- Exact crop of the whole stored first-cut prefix with its terminal
coordinate stub. The same frame retains every actual finite side branch. -/
theorem crop_stopped_parentFrame_nil (h : ℕ) (p : PrefixData (h+1))
    (hEarly : NoEarlierCut h p)
    (hLast : continuationType (p (Fin.last h)) ≤ Real.pi/2) :
    crop (graftPrefix (h+1) p .nil) = (parentFrame h p).fill .nil :=
  crop_graft_parentFrame h p hEarly hLast

/-- Cropping the complete original code gives a root patch in its actual
incoming cell. For a retained incoming red leaf, this is the type-zero cell. -/
theorem blobPatchCell_rootHead (t : AngleTree)
    (ht : StrictAdmissible (patchIncomingType (rootHeadPatch t))
      (packAngleTree t).1 (packAngleTree t).2) :
    BlobPatchCell (rootHeadPatch t) (rootHeadAngles t) := by
  have hPositive : allPositive t := by
    rw [← decode_pack t]
    exact strict_decode_allPositive _ _ _ ht
  exact ⟨strictTree_skeleton_crop t ht,
    rootHead_associatedCount_pos t hPositive,rootHead_PatchCutRules t hPositive⟩

private theorem blobPatchCell_rootHead_half (t : AngleTree) (ht : StrictTree (Real.pi/2) t) :
    BlobPatchCell (rootHeadPatch t) (rootHeadAngles t) := by
  have hIncoming : incomingNonobtuse t := by
    cases t with
    | nil => exact trivial
    | node ab l r => exact (strictTree_node.mp ht).2.2.2.2.1.le
  have hRed : rootHeadIncomingRed t = false := by
    simp [rootHeadIncomingRed, hIncoming]
  have hType : patchIncomingType (rootHeadPatch t) = Real.pi/2 := by
    have hr : ¬RootPortRed (rootHeadPatch t) := by
      unfold rootHeadPatch
      rw [ComponentAdmissible.candidate_RootPortRed, hRed]
      decide
    exact ite_eq_right hr
  apply blobPatchCell_rootHead
  rw [hType]
  exact ht

/-- Strict original half-type angular coordinates give the actual
ordinary root patch, including every original geometric cut rule. -/
theorem ordinaryHalfBlobPatchCell_crop (t : AngleTree)
    (ht : StrictAdmissible halfType.val (packAngleTree t).1 (packAngleTree t).2) :
    BlobPatchCell (candidatePatch (crop t) false) (candidateAngles (crop t) false) := by
  have hIncoming : incomingNonobtuse t := by
    cases t with
    | nil => exact trivial
    | node ab l r => exact (strictTree_node.mp ht).2.2.2.2.1.le
  have hr : rootHeadIncomingRed t = false := by simp [rootHeadIncomingRed,hIncoming]
  exact Eq.mp (congrArg
    (fun b => BlobPatchCell (candidatePatch (crop t) b) (candidateAngles (crop t) b)) hr)
    (blobPatchCell_rootHead_half t ht)

open RootCone

/-- The genuine angular cell support of the half-type first-cut marked
root. Both its strict incoming face and all retained/cut edges come
from the original stopped trajectory. -/
theorem blackMutantAtFirstCut_ae_blobPatchCell :
    ∀ᵐ q ∂cutRecordMeasure halfType, BlobPatchCell (blackMutantAtFirstCut q).1 (blackMutantAtFirstCut q).2.1 := by
  obtain ⟨T⟩ := classical_spine_source_exists halfType
  let P (q : CutRecord) := BlobPatchCell (blackMutantAtFirstCut q).1 (blackMutantAtFirstCut q).2.1
  have hP : MeasurableSet {q | P q} := by
    exact measurableSet_blobSeedCell.preimage (measurable_forgetBlackMutant.comp measurable_blackMutantAtFirstCut)
  change ∀ᵐ q ∂cutRecordMeasure halfType, P q
  rw [cutRecordMeasure, Measure.ae_sum_iff]
  intro h
  rw [ae_map_iff (measurable_recordMk h).aemeasurable hP]
  have hLast : Measurable (fun p : PrefixData (h+1) => continuationType (p (Fin.last h))) :=
    measurable_snd.fst.snd.comp (measurable_pi_apply (Fin.last h))
  have hPre : MeasurableSet {p : PrefixData (h+1) |
      NoEarlierCut h p ∧ continuationType (p (Fin.last h)) ≤ Real.pi/2} :=
    (measurableSet_earlierFree h).inter (measurableSet_le hLast measurable_const)
  have hTarget : MeasurableSet {p : PrefixData (h+1) |
      (NoEarlierCut h p ∧ continuationType (p (Fin.last h)) ≤ Real.pi/2) → P (recordMk h p)} :=
    (hPre.mem.imp (hP.preimage (measurable_recordMk h)).mem).setOf
  have hAll : ∀ᵐ p ∂(prefixMeasure (h+1) halfType.val),
      (NoEarlierCut h p ∧ continuationType (p (Fin.last h)) ≤ Real.pi/2) → P (recordMk h p) := by
    rw [← T.cylinders (h+1)]
    apply (ae_map_iff (Common.measurable_spinePrefix halfType (h+1)).aemeasurable hTarget).mpr
    refine Filter.Eventually.of_forall ?_
    intro w hw
    let p := takePrefix (h+1) w.val
    let t := graftPrefix (h+1) p .nil
    have ht : StrictTree (Real.pi/2) t := strictTree_graft_nil (h+1) halfType.property w
    have hc : crop t = (parentFrame h p).fill .nil := crop_graft_parentFrame h p hw.1 hw.2
    have hIn : incomingNonobtuse t := (graft_incoming h p .nil).mpr (le_of_lt (w.property 0).2.2.1)
    have hr : rootHeadIncomingRed t = false := by simp [rootHeadIncomingRed, hIn]
    let e := blobPatchCell_rootHead_half t ht
    change BlobPatchCell (candidatePatch ((parentFrame h p).fill .nil) false)
      (candidateAngles ((parentFrame h p).fill .nil) false)
    unfold rootHeadPatch rootHeadAngles at e
    rwa [hr, hc] at e
  have hm : cutPrefixMeasure h halfType halfType ≪ prefixMeasure (h+1) halfType.val :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [ae_restrict_of_ae (hm.ae_le hAll), earliestPrefix_support h halfType] with p hp hs
  exact hp hs

end WP.V5.Brownian.BC.OrdinaryOffspring
