import Papers.WP.Proof.Local.ConformalWitness.RoseCurves.ThinSupport
import Papers.WP.Proof.Local.ConformalWitness.LoopSeparation.ActualLoops

/-! Nonseparation of the ORIGINAL short rose circles, not arbitrary generators
chosen by a compact-surface classifier. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.RoseCurves

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.OpenOneFace WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.V5.Local.ConformalWitness.LoopSeparation WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

/-- Removing only a closed subset of a thin spine preserves connectedness of
its genuine connected open complement. This is an ordinary topology lemma. -/
theorem open_sdiff_connected_of_thin_spine {X : Type*} [TopologicalSpace X]
    (G C V : Set X) (hG : interior G = ∅) (hCG : C ⊆ G)
    (hV : IsOpen V) (hc : IsConnected (V \ G)) : IsConnected (V \ C) := by
  apply hc.subset_closure
  · exact fun _ hx => ⟨hx.1, fun h => hx.2 (hCG h)⟩
  · have hd : Dense Gᶜ := interior_eq_empty_iff_dense_compl.mp hG
    exact fun _ hx => hd.open_subset_closure_inter hV hx.1

/-- Each of the two SAME original projected segments is nonseparating in the
entire actual ambient quotient. The original geometry supplies thinness and
one actual open one-face neighborhood; no pi1 injection is presumed. -/
theorem original_rose_circles_nonseparating (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    ∀ i, IsPathConnected (range (projectedSegment Gamma (a i)))ᶜ := by
  let := nativeMetric Gamma
  let := actualAmbientChartedSpace Gamma
  let := ChartedSpace.locallyPathConnectedSpace (H := ℂ) (M := OrbitSurface Gamma)
  let G := ⋃ i : Fin 2, range (projectedSegment Gamma (a i))
  obtain ⟨V, hV, hGV, _, hConn⟩ :=
    exists_actual_open_one_face Gamma a ha hf hcross hAlt univ isOpen_univ (subset_univ _)
  intro i
  have hC : IsCompact (range (projectedSegment Gamma (a i))) :=
    isCompact_range (continuous_projectedSegment Gamma (a i))
  have hCG : range (projectedSegment Gamma (a i)) ⊆ G :=
    fun _ hp => mem_iUnion.mpr ⟨i, hp⟩
  have hc : IsConnected (V \ range (projectedSegment Gamma (a i))) :=
    open_sdiff_connected_of_thin_spine G _ V (original_support_interior_empty Gamma a)
      hCG hV hConn.isConnected
  apply actual_complement_pathConnected Gamma _ hC.isClosed
    ⟨_, ⟨0, rfl⟩⟩ V hV (hCG.trans hGV)
  exact (hV.sdiff hC.isClosed).isConnected_iff_isPathConnected.mp hc

/-- Literal ClosedLoop with the original Klein chord map and original deck
endpoint equation. It is not a newly chosen free homotopy representative. -/
def originalLoop (Gamma : SurfaceGroup) (a : PSL2) (ha : a ∈ Gamma.val.group) :
    ClosedLoop (OrbitSurface Gamma) where
  map := ⟨projectedSegment Gamma a, continuous_projectedSegment Gamma a⟩
  closed := projectedSegment_endpoints Gamma ha

@[simp] theorem originalLoop_trace (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) :
    (originalLoop Gamma a ha).trace = range (projectedSegment Gamma a) := rfl

theorem originalLoop_circleMap (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) :
    (originalLoop Gamma a ha).circleMap = circleMap Gamma ha := by
  ext t
  induction t using Quot.ind with
  | _ s => rfl

/-- The same original short loops are Simple and bound neither a disk nor an
actual proper cusp end, with whole ambient path-connected complements. -/
theorem original_rose_loops_exclude_disk_cusp (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    letI := nativeMetric Gamma
    ∀ i, (originalLoop Gamma (a i) (ha i)).Simple ∧
      IsPathConnected (originalLoop Gamma (a i) (ha i)).traceᶜ ∧
      IsEmpty (DiskBoundedBy (originalLoop Gamma (a i) (ha i))) ∧
      IsEmpty (CuspEndBoundedBy (originalLoop Gamma (a i) (ha i))) := by
  let := nativeMetric Gamma
  intro i
  have hs : (originalLoop Gamma (a i) (ha i)).Simple := by
    apply simple_of_circleMap_injective
    rw [originalLoop_circleMap]
    exact ((circleMap_isEmbedding_iff Gamma (ha i)).mpr (hf i)).injective
  have hc : IsPathConnected (originalLoop Gamma (a i) (ha i)).traceᶜ :=
    original_rose_circles_nonseparating Gamma a ha hf hcross hAlt i
  exact ⟨hs, hc, no_disk_or_cusp_of_nonseparating _ hc⟩

end WP.V5.Local.ConformalWitness.RoseCurves
