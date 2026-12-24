import Papers.WP.Proof.Local.ClusterBoundaries.BoundaryIndex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterBoundaries
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.SupportCut WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem allBoundaryAxis_exists_support (i : Fin (allBoundaryClasses B hc h W D P).card) :
    ∃ c : SupportCluster B hc h W D,
      ∃ k : Fin (boundaryClasses (clusterSupport B hc h W D P c.val c.property).piece).card,
        allBoundaryAxes B hc h W D P i = boundaryAxes
          (clusterSupport B hc h W D P c.val c.property).piece h k := by
  obtain ⟨⟨c, j⟩, ht⟩ := allBoundaryClass_exists_slot B hc h W D P i
  obtain ⟨k, hk⟩ := boundarySlot_exists_class
    (clusterSupport B hc h W D P c.val c.property).piece j
  refine ⟨c, k, ?_⟩
  apply congrArg (sourceCurveAxis B.surface B.curves h)
  exact ht.symm.trans hk.symm

theorem allBoundaryAxes_simple (i : Fin (allBoundaryClasses B hc h W D P).card) :
    Set.InjOn (fun t : ℝ => projection (sourceGroup B.surface h) ((allBoundaryAxes B hc h W D P i).axis t))
      (Ico 0 (allBoundaryAxes B hc h W D P i).period) := by
  obtain ⟨c, k, he⟩ := allBoundaryAxis_exists_support B hc h W D P i
  rw [he]
  exact boundaryAxes_simple (clusterSupport B hc h W D P c.val c.property).piece hc h k

theorem support_cut_subset_global (c : SupportCluster B hc h W D) :
    downstairsCut (sourceGroup B.surface h)
      (boundaryAxes (clusterSupport B hc h W D P c.val c.property).piece h) ⊆
        downstairsCut (sourceGroup B.surface h) (allBoundaryAxes B hc h W D P) := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := boundaryClass_exists_slot
    (clusterSupport B hc h W D P c.val c.property).piece k
  let t : SupportSlot B hc h W D P := ⟨c, j⟩
  let i := supportSlotToCut B hc h W D P t
  have he : allBoundaryClass B hc h W D P i =
      boundaryClass (clusterSupport B hc h W D P c.val c.property).piece k :=
    (allBoundaryClass_slotToCut B hc h W D P t).trans hj
  have ha : allBoundaryAxes B hc h W D P i =
      boundaryAxes (clusterSupport B hc h W D P c.val c.property).piece h k :=
    congrArg (sourceCurveAxis B.surface B.curves h) he
  exact mem_iUnion.mpr ⟨i, by rwa [ha]⟩

/-- The assembled geometric cut is EXACTLY the union of the same actual
individual supporting boundaries. Formal slots are still the unquotiented
SupportSlot sigma type; this equality does not erase slot multiplicities. -/
theorem allBoundaryCut_eq_union :
    downstairsCut (sourceGroup B.surface h) (allBoundaryAxes B hc h W D P) =
      ⋃ c : SupportCluster B hc h W D, downstairsCut (sourceGroup B.surface h)
        (boundaryAxes (clusterSupport B hc h W D P c.val c.property).piece h) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨c, k, he⟩ := allBoundaryAxis_exists_support B hc h W D P i
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨k, by rwa [he] at hi⟩⟩
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_iUnion.mp hx
    exact support_cut_subset_global B hc h W D P c hcx

/-- Every original axial word whose graph cluster is nonannular avoids the
ENTIRE geometric boundary set assembled from all nonannular graph clusters.
The claim does not require or assert the pending cross-support disjointness
of these boundary curves. -/
theorem nonannular_word_avoids_global_cut (w : axialWords W)
    (hw : Nonannular B hc h W D (wordCluster B hc h W D w)) :
    Disjoint (projection (sourceGroup B.surface h) '' axisSet w.val)
      (downstairsCut (sourceGroup B.surface h) (allBoundaryAxes B hc h W D P)) := by
  rw [Set.disjoint_left]
  intro x hx hcut
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcut
  obtain ⟨c, k, he⟩ := allBoundaryAxis_exists_support B hc h W D P i
  have hp : x ∈ downstairsCut (sourceGroup B.surface h)
      (boundaryAxes (clusterSupport B hc h W D P c.val c.property).piece h) := by
    apply mem_iUnion.mpr
    exact ⟨k, by rwa [he] at hi⟩
  exact Set.disjoint_left.mp
    (wordTrace_avoids_each_support_cut B hc h W D P c.val c.property w hw) hx hp

/-- A genuine actual-global-cut ellipticity conclusion for these words.
Simple singleton words and cross-support cut simplicity remain separate. -/
theorem nonannular_word_fixes_global_component (w : axialWords W)
    (hw : Nonannular B hc h W D (wordCluster B hc h W D w)) :
    ∃ c : Vertex (sourceGroup B.surface h) (allBoundaryAxes B hc h W D P),
      componentAction (sourceGroup B.surface h) (allBoundaryAxes B hc h W D P) (axialWordDeck D w) c = c := by
  apply axis_avoids_cut_elliptic
  · exact (Finset.mem_filter.mp w.property).2
  · exact nonannular_word_avoids_global_cut B hc h W D P w hw

end WP.V5.Local.ClusterBoundaries
