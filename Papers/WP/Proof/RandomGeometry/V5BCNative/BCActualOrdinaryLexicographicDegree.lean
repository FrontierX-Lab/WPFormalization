import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryExplorationChildren
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMeasurableWord
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteBridgeCycleProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryFiniteWordParsing
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCropHalves
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport

/-! Read the real ordered black offspring word recursively from the original
ordinary angular tree. Each recursive call uses a complete physical child. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentOriginal
open WP.V5.Brownian.BC.Geometry FiniteForestCoding

/-- Ordinary half-type trees with the actual right-angle null strata removed. -/
abbrev OrdinaryExplorationTree :=
  {t : StrictFiniteTree (Real.pi / 2) // noRightCubicAngles t.val}

private def explorationCrop (t : OrdinaryExplorationTree) : CroppedTree :=
  crop (decode t.val.val.1 t.val.val.2)

private def explorationSkeleton (t : OrdinaryExplorationTree) : Shape :=
  (skeletonCell (explorationCrop t)).1

private abbrev ExplorationBlackPort (t : OrdinaryExplorationTree) :=
  {i : LeafNodeIndex (explorationSkeleton t) // firstRed (explorationCrop t) ≠ some i}

private theorem explorationRootIndex (t : OrdinaryExplorationTree) :
    ∃ a : OrdinaryFiniteGraftIndex t.val.val.1,
      t.val.val.2 ∈ ordinaryFiniteGraftFibre t.val.val.1 a ∧
      a.val = ⟨explorationSkeleton t, firstRed (explorationCrop t),
        fun j => (croppedLeafCell (explorationCrop t) j).1,
        croppedLeafCell_red_shape (explorationCrop t)⟩ := by
  let T := t.val.val
  let c := explorationCrop t
  let s := explorationSkeleton t
  let x := (skeletonCell c).2
  let red := firstRed c
  let shape (j : LeafNodeIndex s) := (croppedLeafCell c j).1
  let children (j : LeafNodeIndex s) := (croppedLeafCell c j).2
  have hStrict : StrictAdmissible halfType.val T.1 T.2 := t.val.property
  have hPos := strict_decode_allPositive T.1 _ T.2 hStrict
  have hPack : T = ⟨graftLeafShapes s shape, (splitGraftedLeaves s shape).symm (x, children)⟩ :=
    (pack_decode _ _).symm.trans (pack_actual_tree_eq_grafted_leaf_cells _ hPos)
  let hs := congrArg Sigma.fst hPack
  let a : OrdinaryFiniteGraftIndex T.1 := ⟨⟨s, red, shape, croppedLeafCell_red_shape c⟩, hs.symm⟩
  refine ⟨a, ?_, rfl⟩
  change splitOrdinaryFiniteGraft T.1 a T.2 ∈ ordinaryBlackGraftDomain s red shape
  rw [splitOrdinaryFiniteGraft_apply, cast_coordinates_eq_of_cell_eq hPack hs,
    (splitGraftedLeaves s shape).apply_symm_apply]
  have hPacked : StrictAdmissible halfType.val (packAngleTree (decode T.1 T.2)).1
      (packAngleTree (decode T.1 T.2)).2 :=
    (congrArg (fun p : FiniteTree => StrictAdmissible halfType.val p.1 p.2)
      (pack_decode T.1 T.2)).mpr hStrict
  refine ⟨ordinaryHalfBlobPatchCell_crop _ hPacked, ?_, ?_⟩
  · have ht := hPack ▸ hStrict
    have hSide := strictAdmissible_grafted_children halfType.val s shape _ ht
    rwa [(splitGraftedLeaves s shape).apply_symm_apply] at hSide
  · intro j _
    exact incomingNonobtuse_croppedLeafCell c (goodFrontier_crop _ hPos) j

private def explorationChild (t : OrdinaryExplorationTree) (i : ExplorationBlackPort t) :
    OrdinaryExplorationTree := by
  let T := t.val.val
  let raw := decode T.1 T.2
  have hStrict : StrictAdmissible (Real.pi / 2) (packAngleTree raw).1 (packAngleTree raw).2 :=
    (congrArg (fun p : FiniteTree => StrictAdmissible (Real.pi / 2) p.1 p.2)
      (pack_decode T.1 T.2)).mpr t.val.property
  have hNoRight : noRightCubicAngles (packAngleTree raw) := by
    simpa only [raw, pack_decode] using t.property
  exact ⟨⟨croppedLeafCell (explorationCrop t) i.val,
    strictHalf_croppedLeafCell raw _ hStrict hNoRight i.val⟩,
    noRightCubicAngles_croppedLeafCell raw hNoRight i.val⟩

private theorem explorationChild_size_lt (t : OrdinaryExplorationTree)
    (i : ExplorationBlackPort t) :
    (explorationChild t i).val.val.1.numLeaves < t.val.val.1.numLeaves := by
  obtain ⟨a, ha, hRoot⟩ := explorationRootIndex t
  let g : OrdinaryFiniteGraftShape := ⟨explorationSkeleton t, firstRed (explorationCrop t),
    fun j => (croppedLeafCell (explorationCrop t) j).1,
    croppedLeafCell_red_shape (explorationCrop t)⟩
  change a.val = g at hRoot
  have hChild : ∀ j : LeafNodeIndex g.skeleton, g.red ≠ some j →
      (g.children j).numLeaves < t.val.val.1.numLeaves := by
    rw [← hRoot]
    exact ordinaryFiniteGraftFibre_blackChild_numLeaves_lt t.val.val.1 t.val.val.2 a ha
  exact hChild i.val i.property

open Classical in
private def explorationBlackPorts (t : OrdinaryExplorationTree) : List (ExplorationBlackPort t) :=
  ((List.finRange (explorationSkeleton t).numLeaves).map (leafNodeOrder _).symm).filterMap
    fun i => if h : firstRed (explorationCrop t) ≠ some i then some ⟨i, h⟩ else none

/-- The complete original lexicographic child-count word. At a node the
root entry is followed by each whole black-child word in its boundary order. -/
def actualOrdinaryLexicographicDegreeWord (t : OrdinaryExplorationTree) : List ℕ :=
  let ports := explorationBlackPorts t
  ports.length :: ports.flatMap
    (fun i => actualOrdinaryLexicographicDegreeWord (explorationChild t i))
termination_by t.val.val.1.numLeaves
decreasing_by exact explorationChild_size_lt t i

/-- The physical depth-first traversal consumes exactly its pending root. -/
theorem actualOrdinaryLexicographicDegreeWord_read (t : OrdinaryExplorationTree) :
    ReadsOffspringWord 1 (actualOrdinaryLexicographicDegreeWord t) 0 := by
  let m := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using m.wf.induction with
  | h t ih =>
    let word (i : ExplorationBlackPort t) :=
      actualOrdinaryLexicographicDegreeWord (explorationChild t i)
    have hOne (i : ExplorationBlackPort t) : ReadsOffspringWord 1 (word i) 0 :=
      ih (explorationChild t i) (explorationChild_size_lt t i)
    have hForest (ports : List (ExplorationBlackPort t)) :
        ReadsOffspringWord ports.length (ports.flatMap word) 0 := by
      induction ports with
      | nil => exact .empty 0
      | cons i ports ih =>
        have hAdd := (hOne i).addPending ports.length
        rw [Nat.add_comm 1, Nat.zero_add] at hAdd
        exact hAdd.append ih
    rw [actualOrdinaryLexicographicDegreeWord]
    apply ReadsOffspringWord.step
    simpa only [Nat.zero_add, word] using hForest (explorationBlackPorts t)

/-- On the actual ordinary angular tree, the depth-first increment walk
first reaches `-1` at the terminal vertex. Every proper prefix is nonnegative. -/
theorem actualOrdinaryLexicographicDegreeWord_firstPassage (t : OrdinaryExplorationTree) :
    let x := actualOrdinaryLexicographicDegreeWord t
    (x.map fun k : ℕ => (k : ℤ) - 1).sum = -1 ∧
      ∀ m < x.length, 0 ≤ ((x.take m).map fun k : ℕ => (k : ℤ) - 1).sum := by
  intro x
  have hRead : ReadsOffspringWord 1 x 0 := actualOrdinaryLexicographicDegreeWord_read t
  have hTotal := hRead.total
  change (1 : ℤ) + (x.map fun k : ℕ => (k : ℤ) - 1).sum = 0 at hTotal
  refine ⟨by omega, fun m hm => ?_⟩
  have hPrefix := hRead.properPrefix hm
  change 0 < (1 : ℤ) + ((x.take m).map fun k : ℕ => (k : ℤ) - 1).sum at hPrefix
  omega

private theorem bridgeWordWalk_eq_list_take_sum (x : List ℕ) [NeZero x.length]
    (m : ℕ) (hm : m ≤ x.length) :
    bridgeWordWalk (fun i : Fin x.length => (x.get i : ℤ) - 1) m =
      offspringIncrementSum (x.take m) := by
  induction m with
  | zero => simp [bridgeWordWalk, offspringIncrementSum]
  | succ m ih =>
    have h : m < x.length := hm
    have hIndex : Fin.ofNat x.length m = ⟨m, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [bridgeWordWalk, Finset.sum_range_succ, hIndex, List.take_succ_eq_append_getElem h]
    change bridgeWordWalk (fun i : Fin x.length => (x.get i : ℤ) - 1) m +
      ((x.get ⟨m, h⟩ : ℤ) - 1) = _
    rw [ih h.le]
    simp only [offspringIncrementSum, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.get_eq_getElem]

private theorem actualOrdinaryLexicographicDegreeWord_length_pos (t : OrdinaryExplorationTree) :
    0 < (actualOrdinaryLexicographicDegreeWord t).length := by
  rw [actualOrdinaryLexicographicDegreeWord]
  exact Nat.zero_lt_succ _

/-- The original lexicographic word produces the precise finite first-passage
constraint used on the normalized integer product law. -/
theorem actualOrdinaryLexicographicDegreeWord_mem_firstPassage (t : OrdinaryExplorationTree) :
    let x := actualOrdinaryLexicographicDegreeWord t
    let _ : NeZero x.length :=
      ⟨Nat.ne_of_gt (actualOrdinaryLexicographicDegreeWord_length_pos t)⟩
    (fun i : Fin x.length => (x.get i : ℤ) - 1) ∈ firstPassageWord x.length := by
  intro x inst
  obtain ⟨hTerm, hProper⟩ := actualOrdinaryLexicographicDegreeWord_firstPassage t
  change bridgeWordWalk (fun i : Fin x.length => (x.get i : ℤ) - 1) x.length = -1 ∧
    ∀ m : Fin x.length, 0 ≤ bridgeWordWalk (fun i => (x.get i : ℤ) - 1) m.val
  refine ⟨?_, fun m => ?_⟩
  · rw [bridgeWordWalk_eq_list_take_sum x _ le_rfl, List.take_length]
    exact hTerm
  · rw [bridgeWordWalk_eq_list_take_sum x _ m.isLt.le]
    exact hProper m.val m.isLt


private theorem ordinaryRootReadout_recoversExploration (t : OrdinaryExplorationTree) :
    ordinaryRootReadout t.val.val =
      ⟨⟨explorationSkeleton t, firstRed (explorationCrop t)⟩,
        (skeletonCell (explorationCrop t)).2,
        fun j => (explorationChild t j).val.val⟩ := by
  let T := t.val.val
  let c := explorationCrop t
  let s := explorationSkeleton t
  let red := firstRed c
  let x := (skeletonCell c).2
  let y (j : LeafNodeIndex s) := (croppedLeafCell c j).2
  let shapes (j : LeafNodeIndex s) := (croppedLeafCell c j).1
  let g : OrdinaryFiniteGraftShape := ⟨s, red, shapes, croppedLeafCell_red_shape c⟩
  obtain ⟨⟨a, hg⟩, ha, hRoot⟩ := explorationRootIndex t
  change a = g at hRoot
  subst a
  have hPos := strict_decode_allPositive T.1 _ T.2 t.val.property
  have hPack : T = ⟨graftLeafShapes s shapes,
        (splitGraftedLeaves s shapes).symm (x, y)⟩ :=
    (pack_decode _ _).symm.trans (pack_actual_tree_eq_grafted_leaf_cells _ hPos)
  let idx : OrdinaryFiniteGraftIndex T.1 := ⟨g, hg⟩
  have hSplit : splitOrdinaryFiniteGraft T.1 idx T.2 = (x, y) := by
    rw [splitOrdinaryFiniteGraft_apply,
      cast_coordinates_eq_of_cell_eq hPack (congrArg Sigma.fst hPack),
      (splitGraftedLeaves s shapes).apply_symm_apply]
  rw [show ordinaryRootReadout T = ordinaryRootReadoutAt T.1 idx T.2 from
    ordinaryRootReadout_eq_on_fibre T.1 idx T.2 ha]
  unfold ordinaryRootReadoutAt
  rw [hSplit]
  rfl

private theorem ordinaryBoundedDegreeWord_eq_actual (n : ℕ) (t : OrdinaryExplorationTree)
    (h : t.val.val.1.numLeaves ≤ n) :
    ordinaryBoundedDegreeWord n t.val.val = actualOrdinaryLexicographicDegreeWord t := by
  induction n generalizing t with
  | zero => exact (not_lt_of_ge h t.val.val.1.numLeaves_pos).elim
  | succ n ih =>
    let order := explorationBlackPorts t
    have hRec (j : ExplorationBlackPort t) :
        ordinaryBoundedDegreeWord n (explorationChild t j).val.val =
          actualOrdinaryLexicographicDegreeWord (explorationChild t j) :=
      ih (explorationChild t j) (Nat.le_of_lt_succ ((explorationChild_size_lt t j).trans_le h))
    rw [ordinaryBoundedDegreeWord, ordinaryRootReadout_recoversExploration,
      actualOrdinaryLexicographicDegreeWord]
    change order.length :: order.flatMap
        (fun j => ordinaryBoundedDegreeWord n (explorationChild t j).val.val) =
      order.length :: order.flatMap
        (fun j => actualOrdinaryLexicographicDegreeWord (explorationChild t j))
    rw [funext hRec]

/-- The measurable readout is the literal original lexicographic word on
every strict angle tree with the original right-angle null strata removed. -/
theorem ordinaryDegreeWordReadout_eq_actual (t : OrdinaryExplorationTree) :
    ordinaryDegreeWordReadout t.val.val = actualOrdinaryLexicographicDegreeWord t :=
  ordinaryBoundedDegreeWord_eq_actual _ t le_rfl

/-- The original lexicographic degree word is Borel on the actual strict
ordinary angle tree space. -/
theorem measurable_actualOrdinaryLexicographicDegreeWord :
    Measurable actualOrdinaryLexicographicDegreeWord := by
  rw [show actualOrdinaryLexicographicDegreeWord =
      (fun t : OrdinaryExplorationTree => ordinaryDegreeWordReadout t.val.val) from
    funext (fun t => (ordinaryDegreeWordReadout_eq_actual t).symm)]
  exact measurable_ordinaryDegreeWordReadout.comp
    (measurable_subtype_coe.comp measurable_subtype_coe)


/-- A physical black child has the same strict ordinary angle support,
retains the original null-stratum condition, and has fewer actual leaves. -/
theorem ordinaryRootReadout_child_strict_and_size (t : OrdinaryExplorationTree) :
    let r := ordinaryRootReadout t.val.val
    ∀ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
      StrictAdmissible (Real.pi / 2) (r.2.2 j).1 (r.2.2 j).2 ∧
        noRightCubicAngles (r.2.2 j) ∧ (r.2.2 j).1.numLeaves < t.val.val.1.numLeaves := by
  dsimp only
  rw [ordinaryRootReadout_recoversExploration]
  intro j
  exact ⟨(explorationChild t j).val.property, (explorationChild t j).property,
    explorationChild_size_lt t j⟩

/-- On every actual strict ordinary tree, the one-step root recursion
reads the original complete word for every original child. -/
theorem ordinaryDegreeWordReadout_eq_throughRoot (t : OrdinaryExplorationTree) :
    ordinaryDegreeWordReadout t.val.val =
      ordinaryForestWords ordinaryDegreeWordReadout (ordinaryRootReadout t.val.val) := by
  rw [ordinaryDegreeWordReadout_eq_actual, ordinaryRootReadout_recoversExploration,
    actualOrdinaryLexicographicDegreeWord]
  let order := explorationBlackPorts t
  change order.length :: order.flatMap (fun j => actualOrdinaryLexicographicDegreeWord
    (explorationChild t j)) = order.length :: order.flatMap
    (fun j => ordinaryDegreeWordReadout (explorationChild t j).val.val)
  rw [funext (fun j : ExplorationBlackPort t =>
    (ordinaryDegreeWordReadout_eq_actual (explorationChild t j)).symm)]

open MeasureTheory Set

/-- The original critical ordinary law gives zero mass to right cubic
angles in every retained shape. -/
theorem criticalOrdinaryHalf_ae_noRightCubicAngles :
    ∀ᵐ t ∂criticalTreeMeasure (Real.pi / 2), noRightCubicAngles t := by
  rw [ordinary_critical_half_eq_shape_sum]
  apply Measure.ae_sum_iff.mpr
  intro s
  apply Measure.ae_smul_measure
  have hm : Measurable (Sigma.mk s : Coordinates s → FiniteTree) :=
    WP.V5.BC.measurable_sigma_inclusion s
  apply (ae_map_iff hm.aemeasurable measurableSet_noRightCubicAngles).mpr
  rw [← legacy_cellMeasure]
  exact ae_restrict_of_ae (angleVolume_ae_noRightCubicAngles s)

/-- The original measurable degree word satisfies its exact root recursion
almost surely under the unchanged critical ordinary measure. -/
theorem ordinaryDegreeWordReadout_ae_eq_throughRoot :
    ordinaryDegreeWordReadout =ᵐ[criticalTreeMeasure (Real.pi / 2)]
      ordinaryForestWords ordinaryDegreeWordReadout ∘ ordinaryRootReadout := by
  filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
    criticalOrdinaryHalf_ae_noRightCubicAngles] with t hs hr
  exact ordinaryDegreeWordReadout_eq_throughRoot ⟨⟨t, hs⟩, hr⟩

/-- The unconditioned original degree-word law is obtained by composing
the actual independent-child law with its physical boundary-ordered word. -/
theorem ordinaryCriticalHalf_map_degreeWord_branching :
    (criticalTreeMeasure (Real.pi / 2)).map ordinaryDegreeWordReadout =
      (Measure.sum ordinaryRootJointComponent).map
        (ordinaryForestWords ordinaryDegreeWordReadout) := by
  have hm := measurable_ordinaryForestWords measurable_ordinaryDegreeWordReadout
  rw [Measure.map_congr ordinaryDegreeWordReadout_ae_eq_throughRoot,
    ← Measure.map_map hm measurable_ordinaryRootReadout,
    ordinaryCriticalHalf_map_rootReadout]

end WP.V5.Brownian.BC.OrdinaryOffspring
