import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftProjection

/-! The exact change of variables on a fixed marked patch with complete
original child shapes in the native stopped angular measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning FixedCutProduct FirstRecordExact
open WP.V5.Brownian.BC.Geometry

private theorem measurable_graftLeafIncoming (s : Shape) (i : LeafNodeIndex s) :
    Measurable (fun p : ℝ × Coordinates s => graftLeafIncoming p.1 s p.2 i) := by
  induction s with
  | nil => cases i; exact measurable_fst
  | node u l r hl hr =>
    cases u
    cases i with
    | inl i =>
      exact (hl i).comp (((WP.V5.BC.measurable_firstAngles l r).fst.prodMk
          (WP.V5.BC.measurable_leftCoordinates l r)).comp measurable_snd)
    | inr i =>
      exact (hr i).comp (((WP.V5.BC.measurable_firstAngles l r).snd.prodMk
          (WP.V5.BC.measurable_rightCoordinates l r)).comp measurable_snd)

private theorem measurableSet_nonobtuse_graft_child (s : Shape) :
    MeasurableSet {z : Coordinates s | incomingNonobtuse (decode s z)} := by
  cases s with
  | nil => exact MeasurableSet.univ
  | node u l r =>
    cases u
    exact measurableSet_le measurable_const
      ((WP.V5.BC.measurable_firstAngles l r).fst.add (WP.V5.BC.measurable_firstAngles l r).snd)

/-- The root patch and every complete child remain in their original
angle domains. Each black child satisfies the original closed cut test. -/
def ordinaryBlackGraftDomain (s : Shape) (red : Option (LeafNodeIndex s))
    (shape : LeafNodeIndex s → Shape) : Set (Coordinates s × (∀ i, Coordinates (shape i))) :=
  {q | BlobPatchCell ⟨s,red.map Sum.inr⟩ q.1 ∧
    (∀ i, StrictAdmissible (graftLeafIncoming halfType.val s q.1 i) (shape i) (q.2 i)) ∧
    (∀ i, red ≠ some i → incomingNonobtuse (decode (shape i) (q.2 i)))}

theorem measurableSet_ordinaryBlackGraftDomain (s : Shape) (red : Option (LeafNodeIndex s))
    (shape : LeafNodeIndex s → Shape) : MeasurableSet (ordinaryBlackGraftDomain s red shape) := by
  let A := Coordinates s × (∀ i, Coordinates (shape i))
  have hRoot : MeasurableSet {q : A | BlobPatchCell ⟨s,red.map Sum.inr⟩ q.1} :=
    (CyclicReroot.measurableSet_blobPatchCell _).preimage measurable_fst
  have hSide (i : LeafNodeIndex s) : MeasurableSet {q : A |
      StrictAdmissible (graftLeafIncoming halfType.val s q.1 i) (shape i) (q.2 i)} :=
    (CyclicReroot.measurableSet_strictAdmissible_joint (shape i)).preimage
      (((measurable_graftLeafIncoming s i).comp (measurable_const.prodMk measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hCut (i : LeafNodeIndex s) : MeasurableSet {q : A |
      red ≠ some i → incomingNonobtuse (decode (shape i) (q.2 i))} := by
    by_cases hi : red = some i
    · simp [hi]
    · have he :
          {q : A | red ≠ some i → incomingNonobtuse (decode (shape i) (q.2 i))} =
            {q : A | incomingNonobtuse (decode (shape i) (q.2 i))} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h hi,fun h _ => h⟩
      rw [he]
      exact (measurableSet_nonobtuse_graft_child (shape i)).preimage
        ((measurable_pi_apply i).comp measurable_snd)
  have hCount : Countable (LeafNodeIndex s) := inferInstance
  have he : ordinaryBlackGraftDomain s red shape =
      {q : A | BlobPatchCell ⟨s,red.map Sum.inr⟩ q.1} ∩
        ((⋂ i, {q : A | StrictAdmissible (graftLeafIncoming halfType.val s q.1 i) (shape i) (q.2 i)}) ∩
         (⋂ i, {q : A | red ≠ some i → incomingNonobtuse (decode (shape i) (q.2 i))})) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [he]
  exact hRoot.inter ((MeasurableSet.iInter hSide).inter (MeasurableSet.iInter hCut))

private def angleCoordinatesCongr (s t : Shape) (h : s = t) : Coordinates s ≃ᵐ Coordinates t := by
  subst t
  exact MeasurableEquiv.refl _

private theorem angleCoordinatesCongr_apply (s t : Shape) (h : s = t) (x : Coordinates s) :
    angleCoordinatesCongr s t h x = cast (congrArg Coordinates h) x := by
  subst t
  rfl

private theorem angleCoordinatesCongr_symm_apply (s t : Shape) (h : s = t) (x : Coordinates t) :
    (angleCoordinatesCongr s t h).symm x = cast (congrArg Coordinates h.symm) x := by
  subst t
  rfl

private theorem measurePreserving_angleCoordinatesCongr (s t : Shape) (h : s = t) :
    MeasurePreserving (angleCoordinatesCongr s t h) (WP.V5.BC.angleVolume s)
      (WP.V5.BC.angleVolume t) := by
  subst t
  exact MeasurePreserving.id _

/-- Split the given original stopped coordinates into the native patch and
the actual complete attached child angle arrays. -/
def splitStoppedBlackGraft (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (s : Shape)
    (shape : LeafNodeIndex s → Shape) (hs : c.val.plug .nil = graftLeafShapes s shape) :
    Coordinates (c.val.plug .nil) ≃ᵐ Coordinates s × (∀ i, Coordinates (shape i)) :=
  (angleCoordinatesCongr _ _ hs).trans (splitGraftedLeaves s shape)

/-- The literal graft split is compatible with the dependent transport
between the exact original full shape and the grafted shape. -/
theorem splitStoppedBlackGraft_apply (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (s : Shape)
    (shape : LeafNodeIndex s → Shape) (hs : c.val.plug .nil = graftLeafShapes s shape)
    (x : Coordinates (c.val.plug .nil)) :
    splitStoppedBlackGraft h c s shape hs x =
      splitGraftedLeaves s shape (cast (congrArg Coordinates hs) x) := by
  exact congrArg (splitGraftedLeaves s shape) (angleCoordinatesCongr_apply _ _ hs x)

/-- Membership in the fixed native product domain gives the exact
original stopped coordinate, with its actual cut address and payloads. -/
theorem original_stopped_blackGraft_domain (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (s : Shape)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape) (i : LeafNodeIndex s)
    (hi : red ≠ some i) (hNil : shape i = .nil)
    (hRed : ∀ j, red = some j → shape j = .nil)
    (hCtx : c.val = graftLeafPrefix s shape i)
    (hs : c.val.plug .nil = graftLeafShapes s shape) :
    let e := splitStoppedBlackGraft h c s shape hs
    let D := ordinaryBlackGraftDomain s red shape
    ∀ y ∈ e ⁻¹' D,
      y ∈ halfStoppedPrefixCell h c ∧
      prefixContextAddress c.val = nodeAddress s (embedLeafNode s i) ∧
      crop (decode (c.val.plug .nil) y) =
        fillPatchLeaves s (e y).1 red (fun j => decode (shape j) ((e y).2 j)) := by
  intro e D y hy
  let q := e y
  have hDom : q ∈ ordinaryBlackGraftDomain s red shape := hy
  obtain ⟨hShape, hmem, ha, hc⟩ := actual_stopped_graft_coordinates h c s q.1 red shape q.2 i
    hi hNil hRed hDom.1 hDom.2.1 hDom.2.2 hCtx
  have he : e.symm q = cast (congrArg Coordinates hShape.symm)
      ((splitGraftedLeaves s shape).symm (q.1,q.2)) :=
    angleCoordinatesCongr_symm_apply _ _ hs _
  have hBack : e.symm q = y := e.symm_apply_apply y
  rw [← he, hBack] at hmem hc
  exact ⟨hmem,ha,hc⟩

/-- On the native fixed shape fibre, the same original stopped cut reads
the prescribed marked root patch and every other complete actual child. -/
theorem original_stopped_blackGraft_readout (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (s : Shape)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape) (i : LeafNodeIndex s)
    (hi : red ≠ some i) (hNil : shape i = .nil)
    (hRed : ∀ j, red = some j → shape j = .nil)
    (hCtx : c.val = graftLeafPrefix s shape i)
    (hs : c.val.plug .nil = graftLeafShapes s shape) :
    let e := splitStoppedBlackGraft h c s shape hs
    ∀ y ∈ e ⁻¹' ordinaryBlackGraftDomain s red shape,
      let record := recordMk h (prefixCellReadout h c y)
      let d := blackMutantAtFirstCut record
      forgetBlackMutant d = ⟨⟨s,red.map Sum.inr⟩,(e y).1⟩ ∧
      vertexAddress d.1.shape (embedLeaf d.1.shape d.2.2.val.val) =
        some (nodeAddress s (embedLeafNode s i)) ∧
      ∀ j, red ≠ some j → j ≠ i →
        blackSiblingAtFirstCut record (nodeAddress s (embedLeafNode s j)) =
          some (decode (shape j) ((e y).2 j)) := by
  intro e y hy record d
  obtain ⟨hMem,hAddr,hCrop⟩ := original_stopped_blackGraft_domain h c s red shape i hi hNil hRed hCtx hs y hy
  have hActual := actual_blackMutant_projection_of_stopped_graft h c y s (e y).1 red i hi
    (fun j => decode (shape j) ((e y).2 j)) hMem hAddr hCrop
  refine ⟨congrArg forgetBlackMutant hActual.1,?_,hActual.2⟩
  have hD : d = _ := hActual.1
  rw [hD]
  rfl

/-- On the actual closed-cut fibre of one original prefix shape, the
restricted source volume pushes forward to the native product volume
restricted exactly by the same root and child conditions. -/
theorem original_stopped_blackGraft_volume (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (s : Shape)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape) (i : LeafNodeIndex s)
    (hi : red ≠ some i) (hNil : shape i = .nil)
    (hRed : ∀ j, red = some j → shape j = .nil)
    (hCtx : c.val = graftLeafPrefix s shape i)
    (hs : c.val.plug .nil = graftLeafShapes s shape) :
    let e := splitStoppedBlackGraft h c s shape hs
    let D := ordinaryBlackGraftDomain s red shape
    (((WP.V5.BC.angleVolume (c.val.plug .nil)).restrict
        (halfStoppedPrefixCell h c ∩ e ⁻¹' D)).map e) =
      ((WP.V5.BC.angleVolume s).prod (Measure.pi fun j => WP.V5.BC.angleVolume (shape j))).restrict D := by
  intro e D
  have hSub : e ⁻¹' D ⊆ halfStoppedPrefixCell h c := by
    intro y hy
    exact (original_stopped_blackGraft_domain h c s red shape i hi hNil hRed hCtx hs y hy).1
  have hm : MeasurePreserving e (WP.V5.BC.angleVolume (c.val.plug .nil))
      ((WP.V5.BC.angleVolume s).prod (Measure.pi fun j => WP.V5.BC.angleVolume (shape j))) :=
    (measurePreserving_splitGraftedLeaves s shape).comp (measurePreserving_angleCoordinatesCongr _ _ hs)
  rw [inter_eq_right.mpr hSub, ← Measure.restrict_map e.measurable
    (measurableSet_ordinaryBlackGraftDomain s red shape), hm.map_eq]

end WP.V5.Brownian.BC.OrdinaryOffspring
