import Papers.WP.Proof.Local.CyclicSupport.Clusters

/-! The cyclic nonsimple branch obtains a genuine same-source based
carrier from its ONE actual nonsimple closed geodesic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CyclicSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CarrierWords WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCut WP.V5.Local.CutTree WP.V5.Local.FilledComponent
open WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem full_cut_read_frontier_of_boundary_eq (s : SupportCluster B hc h W D)
    (he : fullCutClasses B hc h W D P = boundaryClasses (clusterSupport B hc h W D P s.val s.property).piece) :
    downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P) =
      sourceRead B.surface hc h '' frontier (filledInterior B hc h W D P s) := by
  rw [fullCut_eq_source_union,he]
  apply congrArg (fun U : Set B.surface.Point => sourceRead B.surface hc h '' U)
  unfold filledInterior
  rw [(clusterSupport B hc h W D P s.val s.property).region.frontier_image]
  ext p
  simp only [Set.mem_iUnion,boundaryClasses,Finset.mem_image]
  constructor
  · rintro ⟨q,⟨j,hj,rfl⟩,hp⟩
    exact ⟨j,hp⟩
  · rintro ⟨j,hp⟩
    exact ⟨_,⟨j,Finset.mem_univ _,rfl⟩,hp⟩

theorem cyclic_nonsimple_actual_carrier
    (c : PSL2) (hPrim : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
    (hW : ∀ w ∈ W, w ∈ Subgroup.zpowers c) (w0 : axialWords W)
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves W D w0)) :
    ∃ (s : SupportCluster B hc h W D)
      (v : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P)),
      (Subgroup.zpowers c ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v).map
        (sourceGroup B.surface h).val.group.subtype) ∧
      (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v ∩ liftedInterior B hc h W D P s).Nonempty ∧
      fullCutClasses B hc h W D P = boundaryClasses (clusterSupport B hc h W D P s.val s.property).piece := by
  let d := wordCluster B hc h W D w0
  have hd := cyclic_all_clusters_nonannular B hc h W D c hPrim hW w0 hNS d
  let s : SupportCluster B hc h W D := ⟨d,hd⟩
  let Q := clusterSupport B hc h W D P s.val s.property
  have he := cyclic_nonsimple_full_cut_eq_boundary B hc h W D c hPrim hW w0 P hNS s
  have hRead := full_cut_read_frontier_of_boundary_eq B hc h W D P s he
  have hAxisSource (t : ℝ) : B.surface.project ((D w0).root.axis t) ∈ filledInterior B hc h W D P s := by
    apply Q.contains _ (wordClass_mem_cluster B hc h W D w0)
    rw [closedWordClass_trace B.surface hc h B.curves W D w0]
    exact ⟨_,(D w0).axisSet_eq.symm ▸ mem_range_self t,rfl⟩
  have hOpen (t : ℝ) : (D w0).root.axis t ∈ cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := by
    intro hp
    rw [hRead] at hp
    obtain ⟨p,hpFr,hpEq⟩ := hp
    have he' : p = B.surface.project ((D w0).root.axis t) :=
      (sourceRead B.surface hc h).injective (hpEq.trans (sourceRead_project B.surface hc h _).symm)
    have hFr : B.surface.project ((D w0).root.axis t) ∈ frontier (filledInterior B hc h W D P s) := by
      rw [← he']; exact hpFr
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Q.piece.image_open) hFr (hAxisSource t)
  obtain ⟨v,hAxisComp⟩ := continuous_axis_in_component _ _ (D w0).root.axis (D w0).root.isometry.continuous hOpen
  have hRootFix := axial_in_component_fixes _ _ (D w0).root.deck (D w0).root.axis (D w0).root.period
    (D w0).root.translates v hAxisComp
  have hRootMem : ((D w0).root.deck : PSL2) ∈
      (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v).map
        (sourceGroup B.surface h).val.group.subtype := Subgroup.mem_map.mpr ⟨_,hRootFix,rfl⟩
  have hEntry : c ∈ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v).map
      (sourceGroup B.surface h).val.group.subtype := by
    rcases cyclic_word_root_eq_or_inverse B h W D c hPrim hW w0 with hr | hr
    · rwa [← hr]
    · have hi := ((componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v).map
        (sourceGroup B.surface h).val.group.subtype).inv_mem hRootMem
      rwa [hr,inv_inv] at hi
  exact ⟨s,v,Subgroup.zpowers_le.mpr hEntry,⟨(D w0).root.axis 0,hAxisComp 0,hAxisSource 0⟩,he⟩

theorem cyclic_tuple_nonsimple_actual_carrier {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (hcyc : IsCyclic (tupleGeneratedGroup a))
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (w0 : axialWords (shortBasedWords a))
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords a) D w0)) :
    ∃ (s : SupportCluster B hc h (shortBasedWords a) D)
      (v : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P)),
      (tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fullCutAxes B hc h (shortBasedWords a) D P) v).map (sourceGroup B.surface h).val.group.subtype) ∧
      (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) v ∩
        liftedInterior B hc h (shortBasedWords a) D P s).Nonempty ∧
      fullCutClasses B hc h (shortBasedWords a) D P =
        boundaryClasses (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece := by
  obtain ⟨i,hi,hpair⟩ := cyclic_tuple_generated_by_entry _ a hj ha hcyc
  have hWords (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers (a i) :=
    hi ▸ shortBasedWords_mem_generated a w hw
  obtain ⟨s,v,hCarry,hMeet,hCut⟩ := cyclic_nonsimple_actual_carrier B hc h (shortBasedWords a) D P (a i) (ha i) hWords w0 hNS
  refine ⟨s,v,?_,hMeet,hCut⟩
  rwa [hi]

end WP.V5.Local.CyclicSupport
