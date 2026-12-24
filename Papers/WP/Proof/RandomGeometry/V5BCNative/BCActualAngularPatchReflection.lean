import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularLeafReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.SideAngles

/-! The native angular patch measure is invariant under reflection of the
actual boundary ports, angles and cubic incidence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot

open MeasureTheory Set Common VertexRoot
open WP.V5.Brownian.BC.Geometry

private def reflectedNodeEquiv : (s : Shape) → NodeIndex s ≃ NodeIndex (reflectedShape s)
  | .nil => Equiv.refl _
  | .node () l r => Equiv.sumCongr (Equiv.refl Unit)
    ((Equiv.sumCongr (reflectedNodeEquiv l) (reflectedNodeEquiv r)).trans (Equiv.sumComm _ _))

private def reflectedVertexEquiv (s : Shape) : VertexIndex s ≃ VertexIndex (reflectedShape s) :=
  Equiv.sumCongr (Equiv.refl Unit) (reflectedNodeEquiv s)

private def reflectedCubicEquiv : (s : Shape) → CubicIndex s ≃ CubicIndex (reflectedShape s)
  | .nil => Equiv.refl _
  | .node () l r => Equiv.sumCongr (Equiv.refl Unit)
    ((Equiv.sumCongr (reflectedCubicEquiv l) (reflectedCubicEquiv r)).trans (Equiv.sumComm _ _))

private def reflectedSide : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem reflectedSide_zero : reflectedSide 0 = 0 := by decide +kernel
private theorem reflectedSide_one : reflectedSide 1 = 2 := by decide +kernel
private theorem reflectedSide_two : reflectedSide 2 = 1 := by decide +kernel

private theorem reflectedNode_address (s : Shape) (i : NodeIndex s) :
    nodeAddress (reflectedShape s) (reflectedNodeEquiv s i) = (nodeAddress s i).map Bool.not := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · rfl
    · exact congrArg (List.cons true) (hl i)
    · exact congrArg (List.cons false) (hr i)

private theorem reflectedNode_root (s : Shape) :
    reflectedNodeEquiv s (nodeRootIndex s) = nodeRootIndex (reflectedShape s) := by
  cases s with
  | nil => rfl
  | node u l r => cases u; rfl

private theorem reflectedNode_cubic (s : Shape) (i : CubicIndex s) :
    reflectedNodeEquiv s (embedCubicNode s i) =
      embedCubicNode (reflectedShape s) (reflectedCubicEquiv s i) := by
  induction s with
  | nil => exact Empty.elim i
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inr) (hl i)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hr i)

private theorem reflectedNode_leaf (s : Shape) (i : LeafNodeIndex s) :
    reflectedNodeEquiv s (embedLeafNode s i) =
      embedLeafNode (reflectedShape s) (reflectedLeafNodeEquiv s i) := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with i | i
    · exact congrArg (Sum.inr ∘ Sum.inr) (hl i)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hr i)

private theorem reflectedVertex_cubic (s : Shape) (i : CubicIndex s) :
    reflectedVertexEquiv s (vertexPartitionEquiv s (Sum.inl i)) =
      vertexPartitionEquiv (reflectedShape s) (Sum.inl (reflectedCubicEquiv s i)) := by
  rw [vertexPartition_cubic,vertexPartition_cubic]
  exact congrArg Sum.inr (reflectedNode_cubic s i)

private theorem reflectedVertex_leaf (s : Shape) (i : LeafIndex s) :
    reflectedVertexEquiv s (vertexPartitionEquiv s (Sum.inr i)) =
      vertexPartitionEquiv (reflectedShape s) (Sum.inr (reflectedLeafEquiv s i)) := by
  rw [vertexPartition_leaf,vertexPartition_leaf]
  cases i with
  | inl i => rfl
  | inr i => exact congrArg Sum.inr (reflectedNode_leaf s i)

private theorem reflected_indexedDirected (s : Shape) (v w : VertexIndex s) (j k : Fin 3) :
    indexedDirected (reflectedShape s) (reflectedVertexEquiv s v) (reflectedSide j)
        (reflectedVertexEquiv s w) (reflectedSide k) ↔ indexedDirected s v j w k := by
  have hz (j : Fin 3) : reflectedSide j = 0 ↔ j = 0 := by
    constructor
    · intro h
      exact reflectedSide.injective (h.trans reflectedSide_zero.symm)
    · rintro rfl
      exact reflectedSide_zero
  rcases w with w | w
  · exact iff_of_false (indexedDirected_to_incoming _ _ _ w _)
      (indexedDirected_to_incoming _ _ _ w _)
  rcases v with v | v
  · rw [show reflectedVertexEquiv s (Sum.inl v) = Sum.inl v from rfl,
      show reflectedVertexEquiv s (Sum.inr w) = Sum.inr (reflectedNodeEquiv s w) from rfl,
      indexedDirected_incoming, indexedDirected_incoming, hz, hz, ← reflectedNode_root,
      (reflectedNodeEquiv s).apply_eq_iff_eq]
  · rw [show reflectedVertexEquiv s (Sum.inr v) = Sum.inr (reflectedNodeEquiv s v) from rfl,
      show reflectedVertexEquiv s (Sum.inr w) = Sum.inr (reflectedNodeEquiv s w) from rfl,
      indexedDirected_nodes, indexedDirected_nodes]
    simp only [nodeDirected, hz, reflectedNode_address]
    have hm (b : Bool) : reflectedSide (if b then 2 else 1) = if !b then 2 else 1 := by
      cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        reflectedSide_one, reflectedSide_two]
    constructor
    · rintro ⟨hk,b,hw,hj⟩
      refine ⟨hk,!b,?_,reflectedSide.injective ?_⟩
      · have hh := congrArg (List.map Bool.not) hw
        have hId : Bool.not ∘ Bool.not = id := funext Bool.not_not
        simpa only [List.map_map, List.map_append, List.map_cons, List.map_nil,
          hId, List.map_id_fun, id_eq] using hh
      · rw [hj, hm, Bool.not_not]
    · rintro ⟨hk,b,hw,rfl⟩
      refine ⟨hk,!b,?_,hm b⟩
      rw [hw, List.map_append, List.map_cons, List.map_nil]

private theorem reflected_indexedPaired (s : Shape) (v w : VertexIndex s) (j k : Fin 3) :
    indexedPaired (reflectedShape s) (reflectedVertexEquiv s v) (reflectedSide j)
        (reflectedVertexEquiv s w) (reflectedSide k) ↔ indexedPaired s v j w k := by
  exact or_congr (reflected_indexedDirected s v w j k) (reflected_indexedDirected s w v k j)

private theorem reflected_cubicAngles (s : Shape) (x : Coordinates s) (i : CubicIndex s) :
    cubicAngles (reflectedShape s) (reflectedCoordinates s x) (reflectedCubicEquiv s i) =
      (cubicAngles s x i).swap := by
  induction s with
  | nil => exact Empty.elim i
  | node u l r hl hr =>
    cases u
    let y := reflectedCoordinates (.node () l r) x
    have h := reflected_branch_coordinates l r x
    change WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l) y = _ at h
    rw [WP.V5.BC.splitBranch_apply] at h
    rcases i with _ | (i | i)
    · exact congrArg Prod.fst h
    · change cubicAngles (reflectedShape l) (rightCoordinates _ _ y) (reflectedCubicEquiv l i) =
        (cubicAngles l (leftCoordinates l r x) i).swap
      have hR : rightCoordinates (reflectedShape r) (reflectedShape l) y =
          reflectedCoordinates l (leftCoordinates l r x) := congrArg (fun z => z.2.2) h
      rw [hR, hl]
    · change cubicAngles (reflectedShape r) (leftCoordinates _ _ y) (reflectedCubicEquiv r i) =
        (cubicAngles r (rightCoordinates l r x) i).swap
      have hL : leftCoordinates (reflectedShape r) (reflectedShape l) y =
          reflectedCoordinates r (rightCoordinates l r x) := congrArg (fun z => z.2.1) h
      rw [hL, hr]

private theorem reflected_headNonobtuse (ab : ℝ × ℝ) (h : ab ∈ positiveAngleTriangle)
    (j : Fin 3) : headNonobtuse ab.swap (reflectedSide j) ↔ headNonobtuse ab j := by
  have h' : ab.swap ∈ positiveAngleTriangle := ⟨h.2.1,h.1,by simpa [add_comm] using h.2.2⟩
  fin_cases j
  · change headNonobtuse ab.swap (reflectedSide 0) ↔ headNonobtuse ab 0
    rw [show reflectedSide 0 = 0 from reflectedSide_zero,
      headNonobtuse_incoming_iff _ h', headNonobtuse_incoming_iff _ h]
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm ab.2 ab.1]
  · change headNonobtuse ab.swap (reflectedSide 1) ↔ headNonobtuse ab 1
    rw [show reflectedSide 1 = 2 from reflectedSide_one,
      headNonobtuse_right_iff _ h', headNonobtuse_left_iff _ h]
    rfl
  · change headNonobtuse ab.swap (reflectedSide 2) ↔ headNonobtuse ab 2
    rw [show reflectedSide 2 = 1 from reflectedSide_two,
      headNonobtuse_left_iff _ h', headNonobtuse_right_iff _ h]
    rfl

private theorem reflected_NonobtuseHalf (t : FiniteTree) (h : StrictAdmissible 0 t.1 t.2)
    (v : VertexIndex t.1) (j : Fin 3) :
    NonobtuseHalf (.inl (reflectFiniteTree t)) (vertexIndexEquiv (reflectFiniteTree t)
        (reflectedVertexEquiv t.1 v)) (reflectedSide j) ↔
      NonobtuseHalf (.inl t) (vertexIndexEquiv t v) j := by
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective v
  rcases i with i | i
  · rw [reflectedVertex_cubic]
    change NonobtuseHalf (.inl (reflectFiniteTree t)) (vertexIndexEquiv (reflectFiniteTree t)
        (vertexPartitionEquiv (reflectFiniteTree t).1 (Sum.inl (reflectedCubicEquiv t.1 i))))
        (reflectedSide j) ↔ _
    have hp := strict_cubicAngles_positive t.1 0 t.2 h i
    have hA := actual_vertexAngles_cubic (reflectFiniteTree t) (reflectedCubicEquiv t.1 i)
    change _ = some (cubicAngles (reflectedShape t.1) (reflectedCoordinates t.1 t.2)
      (reflectedCubicEquiv t.1 i)) at hA
    rw [reflected_cubicAngles] at hA
    rw [actual_NonobtuseHalf_head _ _ _ hA,
      actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic t i)]
    exact reflected_headNonobtuse _ hp j
  · rw [reflectedVertex_leaf]
    change NonobtuseHalf (.inl (reflectFiniteTree t)) (vertexIndexEquiv (reflectFiniteTree t)
        (vertexPartitionEquiv (reflectFiniteTree t).1 (Sum.inr (reflectedLeafEquiv t.1 i))))
        (reflectedSide j) ↔ _
    simp only [NonobtuseHalf, actual_vertexAngles_leaf]

/-- The original optional red boundary mark is reflected along with the whole patch. -/
def reflectedPatch (p : PatchShape) : PatchShape :=
  ⟨reflectedShape p.shape,p.redLeaf.map (reflectedLeafEquiv p.shape)⟩

private def reflectedPatchEquiv : Equiv.Perm PatchShape :=
  patchShapeEquiv.trans ((Equiv.sigmaCongr reflectedShapeEquiv
    (fun s => Equiv.optionCongr (reflectedLeafEquiv s))).trans patchShapeEquiv.symm)

private theorem reflectedPatch_rootPortRed (p : PatchShape) :
    RootPortRed (reflectedPatch p) ↔ RootPortRed p := by
  let e := Equiv.optionCongr (reflectedLeafEquiv p.shape)
  change e p.redLeaf = e (some (Sum.inl ())) ↔ p.redLeaf = some (Sum.inl ())
  exact e.apply_eq_iff_eq

private theorem reflectedPatch_redBit (p : PatchShape) : redBit (reflectedPatch p) = redBit p := by
  simp only [redBit,reflectedPatch,Option.isSome_map]

private theorem reflectedPatch_totalDegree (p : PatchShape) :
    VertexRoot.totalDegree (reflectedPatch p) = VertexRoot.totalDegree p := by
  simp only [VertexRoot.totalDegree,leafIndex_card,reflectedPatch,reflectedShape_numLeaves]

private theorem reflectedPatch_blackPorts (p : PatchShape) :
    blackPorts (reflectedPatch p) = blackPorts p := by
  have h := blackPorts_redBit (reflectedPatch p)
  rw [reflectedPatch_redBit, reflectedPatch_totalDegree] at h
  have ho := blackPorts_redBit p
  omega

private theorem reflected_IsInterior (p : PatchShape) (v : VertexIndex p.shape) :
    IsInterior (reflectedPatch p) (reflectedVertexEquiv p.shape v) ↔ IsInterior p v := by
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv p.shape).surjective v
  rcases i with i | i
  · rw [reflectedVertex_cubic]
    exact iff_of_true (isInterior_cubic _ _) (isInterior_cubic _ _)
  · rw [reflectedVertex_leaf]
    change IsInterior (reflectedPatch p)
      (vertexPartitionEquiv (reflectedPatch p).shape (Sum.inr (reflectedLeafEquiv p.shape i))) ↔ _
    rw [isInterior_leaf_iff, isInterior_leaf_iff]
    let e := Equiv.optionCongr (reflectedLeafEquiv p.shape)
    change e p.redLeaf = e (some i) ↔ p.redLeaf = some i
    exact e.apply_eq_iff_eq

private theorem reflected_patchCutRules (p : PatchShape) (x : Coordinates p.shape)
    (hx : StrictAdmissible 0 p.shape x) :
    PatchCutRules (reflectedPatch p) (reflectedCoordinates p.shape x) ↔ PatchCutRules p x := by
  let t : FiniteTree := ⟨p.shape,x⟩
  let u : FiniteTree := ⟨(reflectedPatch p).shape,reflectedCoordinates p.shape x⟩
  let e := reflectedVertexEquiv p.shape
  have hp (v w : VertexIndex p.shape) (j k : Fin 3) :
      Paired (.inl u) (vertexIndexEquiv u (e v)) (reflectedSide j) (vertexIndexEquiv u (e w))
        (reflectedSide k) ↔ Paired (.inl t) (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k := by
    rw [actual_Paired_indexed, actual_Paired_indexed]
    exact reflected_indexedPaired p.shape v w j k
  have hc (v w : VertexIndex p.shape) (j k : Fin 3) :
      CutPair (.inl u) (vertexIndexEquiv u (e v)) (reflectedSide j) (vertexIndexEquiv u (e w))
        (reflectedSide k) ↔ CutPair (.inl t) (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k := by
    unfold CutPair
    exact and_congr (hp v w j k) (and_congr
      (reflected_NonobtuseHalf t hx v j) (reflected_NonobtuseHalf t hx w k))
  constructor
  · intro h v w j k hpair
    have hh := h (e v) (e w) (reflectedSide j) (reflectedSide k) ((hp v w j k).mpr hpair)
    simpa only [t,u,e,hc,reflected_IsInterior] using hh
  · intro h v w j k hpair
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    obtain ⟨j,rfl⟩ := reflectedSide.surjective j
    obtain ⟨k,rfl⟩ := reflectedSide.surjective k
    simpa only [t,u,e,hc,reflected_IsInterior] using h v w j k ((hp v w j k).mp hpair)

theorem reflected_blobPatchCell_iff (p : PatchShape) (x : Coordinates p.shape) :
    BlobPatchCell (reflectedPatch p) (reflectedCoordinates p.shape x) ↔ BlobPatchCell p x := by
  have hType : patchIncomingType (reflectedPatch p) = patchIncomingType p := by
    classical
    by_cases h : RootPortRed p
    · have hh := (reflectedPatch_rootPortRed p).mpr h
      simp [patchIncomingType, h, hh]
    · have hh : ¬ RootPortRed (reflectedPatch p) :=
        fun hh => h ((reflectedPatch_rootPortRed p).mp hh)
      simp [patchIncomingType, h, hh]
  have hN : associatedCount (reflectedPatch p) = associatedCount p := by
    rw [associatedCount_degree_formula,associatedCount_degree_formula,reflectedPatch_redBit,
      reflectedPatch_totalDegree]
  have hs : StrictAdmissible (patchIncomingType (reflectedPatch p))
      (reflectedPatch p).shape (reflectedCoordinates p.shape x) ↔
        StrictAdmissible (patchIncomingType p) p.shape x := by
    rw [hType]
    exact strictAdmissible_reflectedCoordinates _ _ _
  rw [blobPatchCell_iff_rules,blobPatchCell_iff_rules,hN,hs]
  constructor
  · rintro ⟨hx,hcount,hr⟩
    exact ⟨hx,hcount,(reflected_patchCutRules p x (strict_free _ _ _ hx)).mp hr⟩
  · rintro ⟨hx,hcount,hr⟩
    exact ⟨hx,hcount,(reflected_patchCutRules p x (strict_free _ _ _ hx)).mpr hr⟩

private theorem reflectedCoordinates_patchCell_map (p : PatchShape) :
    (patchCellMeasure p).map (reflectedCoordinates p.shape) =
      patchCellMeasure (reflectedPatch p) := by
  let e := reflectedCoordinates p.shape
  let B := {x | BlobPatchCell (reflectedPatch p) x}
  have he : e ⁻¹' B = {x | BlobPatchCell p x} := by
    ext x
    exact reflected_blobPatchCell_iff p x
  change ((angleVolume p.shape).restrict {x | BlobPatchCell p x}).map e =
    (angleVolume (reflectedShape p.shape)).restrict B
  rw [← he, ← e.restrict_map, (measurePreserving_reflectedCoordinates p.shape).map_eq]

def reflectedRootBlob (d : RootBlobSeed) : RootBlobSeed :=
  ⟨reflectedPatch d.1,reflectedCoordinates d.1.shape d.2⟩

/-- Reflection preserves the genuine angular patch law, including both
red decorations and black boundary cells. -/
theorem reflectedRootBlob_measurePreserving :
    MeasurePreserving reflectedRootBlob rootPatchMeasure rootPatchMeasure := by
  have hm : Measurable reflectedRootBlob := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    exact (WP.V5.BC.measurable_sigma_inclusion (reflectedPatch p)).comp
      (reflectedCoordinates p.shape).measurable
  have hFiber (p : PatchShape) : (rootPatchFiber p).map reflectedRootBlob =
      rootPatchFiber (reflectedPatch p) := by
    rw [rootPatchFiber, Measure.map_map hm (WP.V5.BC.measurable_sigma_inclusion p)]
    let inc : Coordinates (reflectedShape p.shape) → RootBlobSeed :=
      fun x => ⟨reflectedPatch p,x⟩
    have hinc : Measurable inc := WP.V5.BC.measurable_sigma_inclusion (reflectedPatch p)
    change (patchCellMeasure p).map (inc ∘ reflectedCoordinates p.shape) = _
    rw [← Measure.map_map hinc (reflectedCoordinates p.shape).measurable,
      reflectedCoordinates_patchCell_map]
    rfl
  refine ⟨hm,?_⟩
  change (Measure.sum (fun p => patchWeight p • rootPatchFiber p)).map reflectedRootBlob =
    Measure.sum (fun p => patchWeight p • rootPatchFiber p)
  rw [Measure.map_sum hm.aemeasurable]
  simp_rw [Measure.map_smul _ hm.aemeasurable, hFiber]
  have hW (p : PatchShape) : patchWeight p • rootPatchFiber (reflectedPatch p) =
      patchWeight (reflectedPatchEquiv p) • rootPatchFiber (reflectedPatchEquiv p) := by
    change patchWeight p • rootPatchFiber (reflectedPatch p) =
      patchWeight (reflectedPatch p) • rootPatchFiber (reflectedPatch p)
    have h : patchWeight (reflectedPatch p) = patchWeight p := by
      unfold patchWeight
      rw [reflectedPatch_blackPorts,reflectedPatch_redBit]
    rw [h]
  simp_rw [hW]
  exact Measure.sum_comp_equiv reflectedPatchEquiv (fun p => patchWeight p • rootPatchFiber p)

end WP.V5.Brownian.BC.CyclicReroot
