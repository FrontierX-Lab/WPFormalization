import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeOpen
import Papers.WP.Proof.Geometry.ActualTraceComponents.ModelTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.NativeCusp
open Set _root_.Topology
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.PantsCluster

/-- The actual region-open map transfers openness of any real open
subset contained in that region. No global openness is assumed. -/
theorem open_image_in_region {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X → Y) (C A : Set X) (ho : IsOpenMap (fun p : C => j p.val))
    (hA : IsOpen A) (hAC : A ⊆ C) : IsOpen (j '' A) := by
  have him : (fun p : C => j p.val) '' ((Subtype.val : C → X) ⁻¹' A) = j '' A := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩;exact ⟨q.val,hq,rfl⟩
    · rintro ⟨q,hq,rfl⟩;exact ⟨⟨q,hAC hq⟩,hq,rfl⟩
  rw [←him]
  exact ho _ (hA.preimage continuous_subtype_val)

/-- For an actual CLOSED region lying wholly inside a region where j is
open, its ambient frontier is exactly the image of its original frontier.
No missing physical boundary term is discarded. -/
theorem closed_region_frontier_image {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X → Y) (hj : IsClosedEmbedding j) (C S : Set X)
    (ho : IsOpenMap (fun p : C => j p.val)) (hS : IsClosed S) (hSC : S ⊆ C) :
    frontier (j '' S) = j '' frontier S := by
  have hInt : interior (j '' S) = j '' interior S := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := interior_subset hp
      have hsub : j ⁻¹' interior (j '' S) ⊆ S := by
        intro q hq
        exact (hj.injective.mem_set_image.mp (interior_subset hq))
      have hqi : q ∈ interior S :=
        interior_maximal hsub (isOpen_interior.preimage hj.continuous) hp
      exact ⟨q,hqi,rfl⟩
    · exact interior_maximal (image_mono interior_subset)
        (open_image_in_region j C (interior S) ho isOpen_interior (interior_subset.trans hSC))
  rw [(hj.isClosedMap S hS).frontier_eq,hS.frontier_eq,hInt]
  exact (image_sdiff hj.injective S (interior S)).symm

/-- The ACTUAL proper end is transported into the actual complete
quotient by a closed embedding open on the source cylinder. Every normal
CuspEndBoundedBy field is PROVED, not a desired ambient-end assumption. -/
def ambientCuspEnd {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (j : C(X,Y)) (hj : IsClosedEmbedding j) (C : Set X)
    (ho : IsOpenMap (fun p : C => j p.val))
    (f : ClosedLoop X) (E : CuspEndBoundedBy f) (hEC : range E.map ⊆ C) :
    CuspEndBoundedBy (mapClosedLoop j f) where
  map := j.comp E.map
  closedEmbedding := hj.comp E.closedEmbedding
  boundary z := by
    change j (E.map (z,⟨0,by simp⟩)) = (mapClosedLoop j f).circleMap z
    rw [mapClosedLoop_circleMap,E.boundary]
  inner_open := by
    change IsOpen ((fun z => j (E.map z)) '' {p : LoopCircle × Ici (0:ℝ) | 0 < p.2.val})
    rw [←image_image]
    exact open_image_in_region j C _ ho E.inner_open
      ((image_subset_range _ _).trans hEC)
  frontier_eq := by
    change frontier (range (j ∘ E.map)) = (mapClosedLoop j f).trace
    rw [range_comp,closed_region_frontier_image j hj C _ ho E.closedEmbedding.isClosed_range hEC,
      E.frontier_eq,mapClosedLoop_trace]

/-- The whole original end image is preserved literally. -/
theorem ambientCuspEnd_range {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (j : C(X,Y)) (hj : IsClosedEmbedding j) (C : Set X)
    (ho : IsOpenMap (fun p : C => j p.val))
    (f : ClosedLoop X) (E : CuspEndBoundedBy f) (hEC : range E.map ⊆ C) :
    range (ambientCuspEnd j hj C ho f E hEC).map = j '' range E.map :=
  Set.range_comp j E.map

end WP.V5.Stage1.NativeCusp
