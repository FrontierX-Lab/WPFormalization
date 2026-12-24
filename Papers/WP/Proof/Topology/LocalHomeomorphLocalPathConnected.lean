import Papers.WP.Proof.External.CWLocalPathConnected
import Mathlib.Topology.IsLocalHomeomorph

noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierComponents
open Set Filter Topology

/-- A genuine local homeomorphism transfers local path connectedness to its
source, by transporting path-connected neighborhood bases through charts. -/
theorem locallyPathConnected_of_localHomeomorph
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  rw [hasBasis_self]
  intro U hU
  obtain ⟨e, hx, _⟩ := hf x
  let : LocallyPathConnectedSpace e.target := e.open_target.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace e.source :=
    e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let p : e.source := ⟨x, hx⟩
  have hpre : Subtype.val ⁻¹' U ∈ 𝓝 p := continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, ⟨hV, hpV⟩, hsub⟩ := (path_connected_basis p).mem_iff.mp hpre
  refine ⟨Subtype.val '' V, ?_, hpV.image continuous_subtype_val, ?_⟩
  · have hm : Subtype.val '' V ∈ (𝓝 p).map (Subtype.val : e.source → X) :=
      Filter.image_mem_map hV
    rw [e.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq] at hm
    exact hm
  · rintro y ⟨q, hq, rfl⟩
    exact hsub hq

end WP.V5.Stage1.CarrierComponents
