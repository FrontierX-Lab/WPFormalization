import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Lift paths in the actual open complement. A component of the full
preimage projects onto the entire corresponding component downstairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped unitInterval
universe u v

namespace WP.V5.Stage1.SupportRelativeCandidate

/-- In an actual covering of a locally path-connected space, a lifted
component over an open set projects onto the original whole component. -/
theorem covering_image_connectedComponentIn_eq {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    {q : E → B} (hCover : IsCoveringMap q) (S : Set B) (hS : IsOpen S)
    (a : E) (ha : q a ∈ S) :
    q '' connectedComponentIn (q ⁻¹' S) a = connectedComponentIn S (q a) := by
  refine le_antisymm ?_ ?_
  · exact (hCover.continuous.continuousOn.image_connectedComponentIn_subset ha).trans
      (connectedComponentIn_mono (q a) (image_preimage_subset q S))
  · intro b hb
    let D := connectedComponentIn S (q a)
    have hD : IsOpen D := hS.connectedComponentIn
    have hDC : IsConnected D := isConnected_connectedComponentIn_iff.mpr ha
    have hPath := hD.isConnected_iff_isPathConnected.mp hDC
    obtain ⟨p,hp⟩ := hPath.joinedIn (q a) (mem_connectedComponentIn ha) b hb
    let Q := hCover.liftPath p.toContinuousMap a p.source
    have hMap (t : I) : q (Q t) = p t := congrFun (hCover.liftPath_lifts p.toContinuousMap a p.source) t
    have hQ : range Q ⊆ q ⁻¹' S := by
      rintro _ ⟨t,rfl⟩
      change q (Q t) ∈ S
      rw [hMap]
      exact connectedComponentIn_subset _ _ (hp t)
    have haQ : a ∈ range Q := ⟨0,hCover.liftPath_zero p.toContinuousMap a p.source⟩
    have hQ' : range Q ⊆ connectedComponentIn (q ⁻¹' S) a :=
      (isPreconnected_range Q.continuous).subset_connectedComponentIn haQ hQ
    exact ⟨Q 1,hQ' (mem_range_self 1),(hMap 1).trans p.target⟩

end WP.V5.Stage1.SupportRelativeCandidate
