import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourCuspOldShoreLabels
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeSharedChangedCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSharedReplacementWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourCuspSameWaistMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledReferenceSphere

/-! The actual four-ended reference admits a measured elementary
change of its single waist on every mixed external length tuple. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)
open WP.Topology.StandardOrientable CompleteFiniteType
open FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.MarkedReference WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Spectral.PlanarCutoffs
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

private theorem sole_edge_has_two_vertices {n r : ℕ} (D : MulticurveCutData n r) (i : Fin r)
    (hOne : Subsingleton (Fin r)) (hSize : D.components = 2)
    (hConn : D.ConnectedWithin Finset.univ) : D.edgeVertex (i,0) ≠ D.edgeVertex (i,1) := by
  intro h
  have hSame {u v : Fin D.components} (hAdj : D.AdjacentWithin Finset.univ u v) : u = v := by
    obtain ⟨_,_,e,hEdge | hEdge⟩ := hAdj
    · change D.edgeVertex (e,0) = u ∧ D.edgeVertex (e,1) = v at hEdge
      rw [hOne.elim e i] at hEdge
      exact hEdge.1.symm.trans (h.trans hEdge.2)
    · change D.edgeVertex (e,1) = u ∧ D.edgeVertex (e,0) = v at hEdge
      rw [hOne.elim e i] at hEdge
      exact hEdge.1.symm.trans (h.symm.trans hEdge.2)
  let u : Fin D.components := ⟨0,by omega⟩
  let v : Fin D.components := ⟨1,by omega⟩
  have hEq (a b : Fin D.components) (hPath : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) a b) : a = b := by
    induction hPath with
    | refl => rfl
    | tail _ hStep ih => exact ih.trans (hSame hStep)
  have huv := hEq u v (hConn.2 u (Finset.mem_univ u) v (Finset.mem_univ v))
  exact Nat.zero_ne_one (congrArg Fin.val huv)

/-- One actual alternative waist of the original four-ended reference
is realized by a geometric relabelling which preserves every mixed
fixed-length marked WP measure of that reference. The same marking and
changed physical cuff work simultaneously for all length tuples. -/
theorem original_four_cusp_changed_waist_marked_measure_at_plane
    {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [CompactSpace (FilledPoint l.group)]
    (Q : {p : FilledPoint l.group // p ≠
      newPoint l.group (peripheralCuspClassEquiv R.val l P (Fin.last 3))} ≃ₜ ℂ)
    (D : ReferencePants R P 0) (i : Fin (pantsDimension 0 4)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (r : PeripheralRelabelling P σ)
      (b : PSLAxis R.val) (s : ℤ),
      σ (Fin.last 3) = Fin.last 3 ∧ (s = 1 ∨ s = -1) ∧ r.deck (D.axis i).deck = b.deck^s ∧
      curveTrace b ≠ curveTrace (D.axis i) ∧
      ∀ (L : Fin 4 → ℝ) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
        (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ σ)),
        MeasurePreserving (r.markedHomeomorph P L)
          (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  classical
  let Δ := l.group
  let π := OrbitSurface.projection Δ
  let C := actualReferencePantsCut R l P D
  let κ := C.classes
  let β := peripheralCuspClassEquiv R.val l P
  let hf := actual_reference_native_finite_area R l
  let D₀ := cutData Δ κ C.injective C.simple C.disjoint hf β
  have hOne : Subsingleton (Fin (pantsDimension 0 4)) := by
    change Subsingleton (Fin 1)
    infer_instance
  have hSize : D₀.components = 2 := by
    have h := Nat.card_congr (componentEquiv Δ κ C.injective C.simple C.disjoint hf β)
    rw [Nat.card_fin,C.component_count] at h
    exact h.symm
  have hSep := sole_edge_has_two_vertices D₀ i hOne hSize
    (cut_connected Δ κ C.injective C.simple C.disjoint hf β)
  let ι : Fin 0 ↪ Fin (pantsDimension 0 4) := ⟨Fin.elim0,fun a _ _ => a.elim0⟩
  have hOmit (j : Fin (pantsDimension 0 4)) : j ∉ range ι ↔ j = i := by
    refine ⟨fun _ => hOne.elim j i,fun _ => ?_⟩
    rintro ⟨u,_⟩
    exact u.elim0
  have hPants (a : Fin D₀.components) : D₀.genus a = 0 ∧ D₀.boundaryCount a = 3 := by
    have h := actual_pants_cut_boundaryCount_eq_three Δ κ C.injective C.simple C.disjoint hf β
      D.stable rfl C.component_count C.component_topology a
    exact ⟨h.2,h.1⟩
  obtain ⟨κ',hI,hS,hD,_,hNew,_,X,Y,Z,γ,U,V,U',V',
      hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYa,hZa,hU',hV',hUF',hVF',hUV',
      hX',hY',hXb,hYb⟩ :=
    actual_ordered_replacement_reduced_shared_words_on_both_cuts Δ κ C.injective C.simple C.disjoint
      hf β ι i hOmit hSep hPants
  let o := Classes.representative Δ (κ i)
  let a := axisToNative R.val l (D.axis i)
  have hClass : Classes.classOf Δ o = Classes.classOf Δ a :=
    (Classes.class_representative _ _).trans (C.class_eq i)
  obtain ⟨δ,hδ⟩ := native_same_class_axis_translate Δ o a hClass
  let v := nativeTranslatedPrimitiveAxis Δ (δ*γ) (Classes.representative Δ (κ' i))
  let b := axisToPSL R.val l v
  have hWallA : axisLift Δ (κ i) δ = axisWall (D.axis i) := hδ
  have hWallB : axisLift Δ (κ' i) (δ*γ) = axisWall b := by
    change (fun z : ℍ => (δ*γ) • z) '' range (Classes.representative Δ (κ' i)).axis =
      range ((fun z : ℍ => (δ*γ) • z) ∘ (Classes.representative Δ (κ' i)).axis)
    exact (range_comp _ _).symm
  have hTraceA : Classes.trace Δ (κ i) = π '' range (D.axis i).axis := by
    rw [←Classes.class_representative Δ (κ i),hClass,Classes.trace_classOf]
    rfl
  have hTraceB : Classes.trace Δ (κ' i) = π '' range b.axis := by
    change Classes.trace Δ (κ' i) = π '' axisWall b
    rw [←hWallB]
    exact (projection_axisLift Δ (κ' i) (δ*γ)).symm
  have hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period) := by
    intro x hx y hy hxy
    have hProj (z : ℍ) : liftHomeomorph R.val l (π z) = projection R.val z := rfl
    have hπ : π (b.axis x) = π (b.axis y) := by
      apply (liftHomeomorph R.val l).injective
      rw [hProj,hProj]
      exact hxy
    change π ((δ*γ) • (Classes.representative Δ (κ' i)).axis x) =
      π ((δ*γ) • (Classes.representative Δ (κ' i)).axis y) at hπ
    have hRun (z : ℍ) : π ((δ*γ) • z) = π z := OrbitSurface.projection_smul Δ (δ*γ) z
    rw [hRun,hRun] at hπ
    exact hS i hx hy hπ
  have hDifferent : curveTrace b ≠ curveTrace (D.axis i) := by
    intro h
    apply hNew
    apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective Δ
    rw [hTraceB,hTraceA]
    apply (liftHomeomorph R.val l).injective.image_injective
    rw [image_image,image_image]
    exact h
  obtain ⟨W⟩ := actual_simple_psl_cuff_sides R.val b hb
  obtain ⟨A,hA⟩ := original_four_cusp_axis_disk_end_count_of_compact_filling l P Q (D.axis i) (D.simple i)
  obtain ⟨B,hB⟩ := original_four_cusp_axis_disk_end_count_of_compact_filling l P Q b hb
  obtain ⟨σ,r,s,hRoot,hs,hAxis,hSides⟩ := original_normalized_cuff_relabelling_of_equal_bounded_end_count
    P l Q (D.axis i) b (D.sides i) W hb A B (hA.trans hB.symm)
  have hSide {A B : Subgroup (Deck R.val)} (h : A.map r.deck.toMonoidHom = B) :
      ∀ d ∈ B, r.deck.symm d ∈ A := by
    intro d hd
    obtain ⟨u,hu,he⟩ := h.symm ▸ hd
    change r.deck u = d at he
    rwa [←he,r.deck.symm_apply_apply]
  have hAopp : nativeOpposingCuffWords l (orderedCut Δ κ) (κ i) Y Z :=
    ⟨U,V,hU,hV,hUF,hVF,hUV,hY,hZ⟩
  have hBopp : nativeOpposingCuffWords l (orderedCut Δ κ') (κ' i) (γ⁻¹*X*γ) (γ⁻¹*Y*γ) :=
    ⟨U',V',hU',hV',hUF',hVF',hUV',hX',hY'⟩
  have hMem (k : Fin (pantsDimension 0 4) → Classes.Primitive Δ) : k i ∈ orderedCut Δ k :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨σ,r,b,s,hRoot,hs,hAxis,hDifferent,fun L C₀ C₁ => ?_⟩
  rcases hSides with h | h
  · exact original_native_replacement_preserves_single_cuff_marked_measure l D D C₀ C₁ r i hOne
      b W s hs hAxis false (hSide h.1) (hSide h.2)
      _ _ _ _ (hMem κ) (hMem κ') hTraceA hTraceB
      (orderedCut_simple Δ κ C.simple) (orderedCut_simple Δ κ' hS)
      (orderedCut_disjoint Δ κ C.disjoint) (orderedCut_disjoint Δ κ' hD)
      X Y Z γ δ hWallA hWallB hXY hYZ hAopp hBopp hYa hZa hXb hYb
  · exact original_native_replacement_preserves_single_cuff_marked_measure l D D C₀ C₁ r i hOne
      b W s hs hAxis true (hSide h.2) (hSide h.1)
      _ _ _ _ (hMem κ) (hMem κ') hTraceA hTraceB
      (orderedCut_simple Δ κ C.simple) (orderedCut_simple Δ κ' hS)
      (orderedCut_disjoint Δ κ C.disjoint) (orderedCut_disjoint Δ κ' hD)
      X Y Z γ δ hWallA hWallB hXY hYZ hAopp hBopp hYa hZa hXb hYb

/-- The actual four-ended comparison supplies the original marked
measure for a transposition crossing the old waist, with both pairs
on their literal old native vertices. -/
theorem original_four_cusp_crossed_transposition_marked_measure
    {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P 0) (i : Fin (pantsDimension 0 4)) :
    ∃ (j : Fin 4 ≃ Fin 4) (r : PeripheralRelabelling P (Equiv.swap (j 0) (j 2))),
      let C := actualReferencePantsCut R l P D
      let F := orderedCut l.group C.classes
      let β := peripheralCuspClassEquiv R.val l P
      cuspVertex l.group F (β (j 0)) = cuspVertex l.group F (β (j 1)) ∧
      cuspVertex l.group F (β (j 2)) = cuspVertex l.group F (β (j 3)) ∧
      ∀ (L : Fin 4 → ℝ) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
        (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ Equiv.swap (j 0) (j 2))),
        MeasurePreserving (r.markedHomeomorph P L)
          (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  classical
  let Δ := l.group
  let π := OrbitSurface.projection Δ
  let C := actualReferencePantsCut R l P D
  let κ := C.classes
  let β := peripheralCuspClassEquiv R.val l P
  let hf := actual_reference_native_finite_area R l
  let D₀ := cutData Δ κ C.injective C.simple C.disjoint hf β
  have hOne : Subsingleton (Fin (pantsDimension 0 4)) := by
    change Subsingleton (Fin 1)
    infer_instance
  have hSize : D₀.components = 2 := by
    have h := Nat.card_congr (componentEquiv Δ κ C.injective C.simple C.disjoint hf β)
    rw [Nat.card_fin,C.component_count] at h
    exact h.symm
  have hSep := sole_edge_has_two_vertices D₀ i hOne hSize
    (cut_connected Δ κ C.injective C.simple C.disjoint hf β)
  let ι : Fin 0 ↪ Fin (pantsDimension 0 4) := ⟨Fin.elim0,fun a _ _ => a.elim0⟩
  have hOmit (j : Fin (pantsDimension 0 4)) : j ∉ range ι ↔ j = i := by
    refine ⟨fun _ => hOne.elim j i,fun _ => ?_⟩
    rintro ⟨u,_⟩
    exact u.elim0
  have hPants (a : Fin D₀.components) : D₀.genus a = 0 ∧ D₀.boundaryCount a = 3 := by
    have h := actual_pants_cut_boundaryCount_eq_three Δ κ C.injective C.simple C.disjoint hf β
      D.stable rfl C.component_count C.component_topology a
    exact ⟨h.2,h.1⟩
  obtain ⟨κ',hI,hS,hD,_,hNew,_,⟨m⟩,X,Y,Z,γ,U,V,U',V',
      hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYa,hZa,hU',hV',hUF',hVF',hUV',
      hX',hY',hXb,hYb⟩ :=
    actual_ordered_replacement_shared_words_with_marked_partitions Δ κ C.injective C.simple C.disjoint
      hf β ι i hOmit hSep hPants
  let o := Classes.representative Δ (κ i)
  let a := axisToNative R.val l (D.axis i)
  have hClass : Classes.classOf Δ o = Classes.classOf Δ a :=
    (Classes.class_representative _ _).trans (C.class_eq i)
  obtain ⟨δ,hδ⟩ := native_same_class_axis_translate Δ o a hClass
  let v := nativeTranslatedPrimitiveAxis Δ (δ*γ) (Classes.representative Δ (κ' i))
  let b := axisToPSL R.val l v
  have hWallA : axisLift Δ (κ i) δ = axisWall (D.axis i) := hδ
  have hWallB : axisLift Δ (κ' i) (δ*γ) = axisWall b := by
    change (fun z : ℍ => (δ*γ) • z) '' range (Classes.representative Δ (κ' i)).axis =
      range ((fun z : ℍ => (δ*γ) • z) ∘ (Classes.representative Δ (κ' i)).axis)
    exact (range_comp _ _).symm
  have hTraceA : Classes.trace Δ (κ i) = π '' range (D.axis i).axis := by
    rw [←Classes.class_representative Δ (κ i),hClass,Classes.trace_classOf]
    rfl
  have hTraceB : Classes.trace Δ (κ' i) = π '' range b.axis := by
    change Classes.trace Δ (κ' i) = π '' axisWall b
    rw [←hWallB]
    exact (projection_axisLift Δ (κ' i) (δ*γ)).symm
  have hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period) := by
    intro x hx y hy hxy
    have hProj (z : ℍ) : liftHomeomorph R.val l (π z) = projection R.val z := rfl
    have hπ : π (b.axis x) = π (b.axis y) := by
      apply (liftHomeomorph R.val l).injective
      rw [hProj,hProj]
      exact hxy
    change π ((δ*γ) • (Classes.representative Δ (κ' i)).axis x) =
      π ((δ*γ) • (Classes.representative Δ (κ' i)).axis y) at hπ
    have hRun (z : ℍ) : π ((δ*γ) • z) = π z := OrbitSurface.projection_smul Δ (δ*γ) z
    rw [hRun,hRun] at hπ
    exact hS i hx hy hπ
  obtain ⟨W⟩ := actual_simple_psl_cuff_sides R.val b hb
  let K := orderedCut Δ (κ ∘ ι)
  have hK : K = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨j,_,_⟩ := Finset.mem_image.mp hc
    exact j.elim0
  have hW (v : Components Δ K) : componentImage Δ K v = univ := by
    change ambientComponentImage Δ K (GlobalFactory.lift Δ K v) = _
    rw [ambientComponentImage,cutComponent]
    have hOpen : cutOpen Δ K = univ := by
      rw [hK,cutOpen]
      change (π ⁻¹' cutTrace Δ ∅)ᶜ = univ
      have he : cutTrace Δ ∅ = ∅ := by
        ext p
        constructor
        · rintro ⟨c,hc,_⟩
          exact (Finset.notMem_empty _ hc).elim
        · intro hp
          exact (notMem_empty _ hp).elim
      rw [he,preimage_empty,compl_empty]
    rw [hOpen,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ]
    rw [image_univ]
    exact (OrbitSurface.projection_surjective Δ).range_eq
  let η := componentEquiv Δ (κ ∘ ι) (C.injective.comp ι.injective)
    (fun j => C.simple (ι j)) (fun j k hjk => C.disjoint (ι j) (ι k) (ι.injective.ne hjk)) hf β
  let parent := nativeOrderedParentLabel Δ κ C.injective C.simple C.disjoint hf β ι
  let c₀ := η.symm (parent (D₀.edgeVertex (i,0)))
  let E₀ := Homeomorph.setCongr (hW c₀).symm
  let E : OrbitSurface Δ ≃ₜ fourPuncturePlane :=
    (Homeomorph.Set.univ _).symm.trans (E₀.trans m.plane)
  have hRead (z : OrbitSurface Δ) :
      ((Subtype.val ∘ E) z) ∈ leftFourPunctureCircle ↔ z ∈ Classes.trace Δ (κ i) :=
    (m.oldSide (E₀ ⟨z,mem_univ z⟩)).symm
  have hClassOld : (Subtype.val ∘ E) '' Classes.trace Δ (κ i) = leftFourPunctureCircle := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hRead _).mpr hw
    · intro hz
      have hp : z ∈ fourPuncturePlane := (leftFourPunctureCircle_subset) hz
      refine ⟨E.symm ⟨z,hp⟩,?_,?_⟩
      · apply (hRead _).mp
        simpa only [Function.comp_apply,E.apply_symm_apply] using hz
      · simp only [Function.comp_apply,E.apply_symm_apply]
  have hClassNew : (Subtype.val ∘ E) '' Classes.trace Δ (κ' i) =
      m.newFrame '' Metric.sphere (0 : ℂ) 1 := by
    rw [← m.newTrace]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨E₀ ⟨w,mem_univ w⟩,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.val,hw,rfl⟩
  let q : SphereRepresentative := planarCapCenter 4 (by decide) (Fin.last 3)
  obtain ⟨j,filled,r,s,hs,hAxis,hAxisLine,hOld,hMarks,hLast⟩ :=
    original_four_cusp_outer_swap_matches_actual_cuff P l hf (D.axis i) b (D.simple i) hb
      E q m.newFrame m.newInsideZero m.newInsideOne m.newOutsideMinusOne
      (by simpa only [hTraceA,image_image,axisWall,Function.comp_def] using hClassOld)
      (by simpa only [hTraceB,image_image,axisWall,Function.comp_def] using hClassNew)
  have hRegion := actual_normalized_cuff_side_regions_transport R.val (D.axis i) b
    (D.sides i) W hb r.lift r.deck r.lift_equivariant hAxisLine
  have hSides :
      ((componentStabilizer (D.axis i) (D.sides i).left).map r.deck.toMonoidHom =
        componentStabilizer b W.left ∧
      (componentStabilizer (D.axis i) (D.sides i).right).map r.deck.toMonoidHom =
        componentStabilizer b W.right) ∨
      ((componentStabilizer (D.axis i) (D.sides i).left).map r.deck.toMonoidHom =
        componentStabilizer b W.right ∧
      (componentStabilizer (D.axis i) (D.sides i).right).map r.deck.toMonoidHom =
        componentStabilizer b W.left) := by
    rcases hRegion with h | h
    · exact Or.inl ⟨actual_cuff_region_stabilizer_transport R.val (D.axis i) b
        _ _ r.lift r.deck r.lift_equivariant h.1,
        actual_cuff_region_stabilizer_transport R.val (D.axis i) b
          _ _ r.lift r.deck r.lift_equivariant h.2⟩
    · exact Or.inr ⟨actual_cuff_region_stabilizer_transport R.val (D.axis i) b
        _ _ r.lift r.deck r.lift_equivariant h.1,
        actual_cuff_region_stabilizer_transport R.val (D.axis i) b
          _ _ r.lift r.deck r.lift_equivariant h.2⟩
  have hCutTrace : cutTrace Δ (orderedCut Δ κ) = Classes.trace Δ (κ i) := by
    ext z
    constructor
    · rintro ⟨c,hc,hz⟩
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hc
      exact (hOne.elim e i) ▸ hz
    · intro hz
      exact ⟨κ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hz⟩
  have hShores := actual_four_cusp_standard_marks_read_old_shores Δ (orderedCut Δ κ)
    E (hCutTrace.symm ▸ hClassOld) filled q (β ∘ j) hOld hMarks hLast
  have hSide {A B : Subgroup (Deck R.val)} (h : A.map r.deck.toMonoidHom = B) :
      ∀ d ∈ B, r.deck.symm d ∈ A := by
    intro d hd
    obtain ⟨u,hu,he⟩ := h.symm ▸ hd
    change r.deck u = d at he
    rwa [←he,r.deck.symm_apply_apply]
  have hAopp : nativeOpposingCuffWords l (orderedCut Δ κ) (κ i) Y Z :=
    ⟨U,V,hU,hV,hUF,hVF,hUV,hY,hZ⟩
  have hBopp : nativeOpposingCuffWords l (orderedCut Δ κ') (κ' i) (γ⁻¹*X*γ) (γ⁻¹*Y*γ) :=
    ⟨U',V',hU',hV',hUF',hVF',hUV',hX',hY'⟩
  have hMem (k : Fin (pantsDimension 0 4) → Classes.Primitive Δ) : k i ∈ orderedCut Δ k :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨j,r,hShores.1,hShores.2,fun L C₀ C₁ => ?_⟩
  rcases hSides with h | h
  · exact original_native_replacement_preserves_single_cuff_marked_measure l D D C₀ C₁ r i hOne
      b W s hs hAxis false (hSide h.1) (hSide h.2)
      _ _ _ _ (hMem κ) (hMem κ') hTraceA hTraceB
      (orderedCut_simple Δ κ C.simple) (orderedCut_simple Δ κ' hS)
      (orderedCut_disjoint Δ κ C.disjoint) (orderedCut_disjoint Δ κ' hD)
      X Y Z γ δ hWallA hWallB hXY hYZ hAopp hBopp hYa hZa hXb hYb
  · exact original_native_replacement_preserves_single_cuff_marked_measure l D D C₀ C₁ r i hOne
      b W s hs hAxis true (hSide h.2) (hSide h.1)
      _ _ _ _ (hMem κ) (hMem κ') hTraceA hTraceB
      (orderedCut_simple Δ κ C.simple) (orderedCut_simple Δ κ' hS)
      (orderedCut_disjoint Δ κ C.disjoint) (orderedCut_disjoint Δ κ' hD)
      X Y Z γ δ hWallA hWallB hXY hYZ hAopp hBopp hYa hZa hXb hYb

/-- One actual alternative waist of the original four-ended reference
is realized by a geometric relabelling which preserves every mixed
fixed-length marked WP measure of that reference. The same marking and
changed physical cuff work simultaneously for all length tuples. -/
theorem original_four_cusp_changed_waist_marked_measure
    {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P 0) (i : Fin (pantsDimension 0 4)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (r : PeripheralRelabelling P σ)
      (b : PSLAxis R.val) (s : ℤ),
      σ (Fin.last 3) = Fin.last 3 ∧ (s = 1 ∨ s = -1) ∧ r.deck (D.axis i).deck = b.deck^s ∧
      curveTrace b ≠ curveTrace (D.axis i) ∧
      ∀ (L : Fin 4 → ℝ) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
        (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ σ)),
        MeasurePreserving (r.markedHomeomorph P L)
          (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  obtain ⟨Q⟩ := actual_reference_punctured_filling_plane P l D (Fin.last 3)
  let _ : CompactSpace (FilledPoint l.group) :=
    actual_cofinite_filling_compact l.group (actual_reference_native_finite_area R l)
  exact original_four_cusp_changed_waist_marked_measure_at_plane P l Q D i

#print axioms original_four_cusp_crossed_transposition_marked_measure
#print axioms original_four_cusp_changed_waist_marked_measure_at_plane
#print axioms original_four_cusp_changed_waist_marked_measure

end WP.V5.BoundaryRelabelProposal
