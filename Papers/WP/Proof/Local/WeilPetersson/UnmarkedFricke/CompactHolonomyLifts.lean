import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact

/-! Continuous local sections give compact sets of representatives above
compact sets in the actual marked quotient. -/

set_option autoImplicit false

open Set

namespace WP.V5.Local.BorderedSource

/-- A map with continuous local sections admits a compact set of preimages
covering each prescribed compact set in a regular target. -/
theorem exists_compact_representatives_of_local_sections
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y] (q : X → Y)
    (hLocal : ∀ y : Y, ∃ (U : Set Y) (f : Y → X),
      IsOpen U ∧ y ∈ U ∧ ContinuousOn f U ∧ ∀ z ∈ U, q (f z) = z)
    (K : Set Y) (hK : IsCompact K) : ∃ A : Set X, IsCompact A ∧ K ⊆ q '' A := by
  classical
  choose U f hU hMem hCont hSec using hLocal
  have hNear (y : Y) : ∃ V ∈ nhds y, IsClosed V ∧ V ⊆ U y :=
    exists_mem_nhds_isClosed_subset ((hU y).mem_nhds (hMem y))
  choose V hV hClosed hSub using hNear
  have hCover : K ⊆ ⋃ y : Y, interior (V y) :=
    fun y _ => mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (hV y)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun y => interior (V y))
    (fun _ => isOpen_interior) hCover
  let A (y : Y) := f y '' (K ∩ V y)
  have hA (y : Y) : IsCompact (A y) :=
    (hK.inter_right (hClosed y)).image_of_continuousOn ((hCont y).mono (fun _ hz => hSub y hz.2))
  refine ⟨⋃ y ∈ s, A y,s.isCompact_biUnion (fun y _ => hA y),?_⟩
  intro z hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hys,hzV⟩ := mem_iUnion.mp hy
  have hzV' := interior_subset hzV
  have hAz : f y z ∈ A y := mem_image_of_mem _ ⟨hz,hzV'⟩
  exact ⟨f y z,mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hys,hAz⟩⟩,hSec y z (hSub y hzV')⟩

end WP.V5.Local.BorderedSource
