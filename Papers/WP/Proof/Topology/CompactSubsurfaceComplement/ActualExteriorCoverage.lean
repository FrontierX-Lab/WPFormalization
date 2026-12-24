import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.CoverComponentProjection
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualAmbientFullLift
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

/-! Global coverage of the actual ambient complementary components from
local one-sidedness of the original lifted frontier catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

private theorem ambient_orbit_exterior_image_eq_component (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (K : Set (OrbitSurface Γ)) (hK : IsClosed K)
    (a : ℍ) (ha : OrbitSurface.projection Γ a ∈ Kᶜ) :
    OrbitSurface.projection Γ '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ a =
      connectedComponentIn Kᶜ (OrbitSurface.projection Γ a) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  exact covering_image_connectedComponentIn_eq (OrbitSurface.projection_isCoveringMap Γ)
    Kᶜ hK.isOpen_compl a ha

/-- Once each actual frontier point has a small outside neighborhood in
one complete lifted component, the original projected closure contains
no additional attachment from another lift or boundary component. -/
theorem actual_ambient_exterior_closure_image_eq (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (K : Set (OrbitSurface Γ)) (hK : IsClosed K)
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ Kᶜ)
    (hLocal : ∀ a ∈ frontier (OrbitSurface.projection Γ ⁻¹' K),
      ∃ b ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ, ∃ U : Set ℍ, IsOpen U ∧ a ∈ U ∧
        U \ (OrbitSurface.projection Γ ⁻¹' K) ⊆
          connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ b) :
    let π := OrbitSurface.projection Γ
    let V := connectedComponentIn (π ⁻¹' K)ᶜ z
    closure (π '' V) = π '' closure V := by
  dsimp only
  let π := OrbitSurface.projection Γ
  let W := π ⁻¹' K
  let V := connectedComponentIn Wᶜ z
  let D := connectedComponentIn Kᶜ (π z)
  have hD : π '' V = D := ambient_orbit_exterior_image_eq_component Γ K hK z hz
  have hq := OrbitSurface.isOpenQuotientMap_projection Γ
  apply le_antisymm _ (image_closure_subset_closure_image hq.continuous)
  intro y hy
  have hyD : y ∈ closure D := hD ▸ hy
  by_cases hyK : y ∈ K
  · have hyKF : y ∈ frontier K := by
      refine ⟨subset_closure hyK,?_⟩
      intro hyI
      obtain ⟨p,hp,hpD⟩ := mem_closure_iff.mp hyD _ isOpen_interior hyI
      exact (connectedComponentIn_subset _ _ hpD) (interior_subset hp)
    obtain ⟨x,hx⟩ := hq.surjective y
    have hxF : x ∈ frontier W := by
      change x ∈ frontier (π ⁻¹' K)
      rw [← hq.isOpenMap.preimage_frontier_eq_frontier_preimage hq.continuous]
      change OrbitSurface.projection Γ x ∈ frontier K
      exact hx.symm ▸ hyKF
    obtain ⟨b,hb,U,hU,hxU,hSub⟩ := hLocal x hxF
    let V' := connectedComponentIn Wᶜ b
    have hxCl : x ∈ closure V' := by
      have hxO : x ∈ closure Wᶜ := by rw [closure_compl]; exact hxF.2
      apply mem_closure_iff.mpr
      intro T hT hxT
      obtain ⟨p,hp,hP⟩ := mem_closure_iff.mp hxO (T ∩ U) (hT.inter hU) ⟨hxT,hxU⟩
      exact ⟨p,hp.1,hSub ⟨hp.2,hP⟩⟩
    obtain ⟨w,hwO,hwD⟩ := mem_closure_iff.mp hyD (π '' U) (hq.isOpenMap _ hU) ⟨x,hxU,hx⟩
    obtain ⟨a,ha,haProj⟩ := hwO
    have haV' : a ∈ V' := hSub ⟨ha,fun hm => (connectedComponentIn_subset _ _ hwD)
      (haProj ▸ hm)⟩
    have hwIn : w ∈ π '' V := hD.symm ▸ hwD
    obtain ⟨c,hc,hcProj⟩ := hwIn
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ a c).mp (haProj.trans hcProj.symm)
    let H : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
    have hH : H '' W = W := by
      ext p
      constructor
      · rintro ⟨q,hq',rfl⟩
        change OrbitSurface.projection Γ (g • q) ∈ K
        rwa [OrbitSurface.projection_smul]
      · intro hp
        refine ⟨g⁻¹ • p,?_,smul_inv_smul g p⟩
        change OrbitSurface.projection Γ (g⁻¹ • p) ∈ K
        rwa [OrbitSurface.projection_smul]
    have hVV : H '' V' = V := by
      calc
        _ = H '' connectedComponentIn Wᶜ a := congrArg (fun t => H '' t) (connectedComponentIn_eq haV')
        _ = connectedComponentIn Wᶜ c := by
          rw [H.image_connectedComponentIn (connectedComponentIn_subset _ _ haV'),H.image_compl,hH]
          exact congrArg (connectedComponentIn Wᶜ) hg
        _ = V := (connectedComponentIn_eq hc).symm
    have hCx : H x ∈ closure V := by
      rw [←hVV,←H.image_closure]
      exact mem_image_of_mem H hxCl
    refine ⟨H x,hCx,?_⟩
    change OrbitSurface.projection Γ (g • x) = y
    rw [OrbitSurface.projection_smul]
    exact hx
  · have hyCC : (⟨y,hyK⟩ : ↥(Kᶜ)) ∈ closure ((Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' D) := by
      have hImage : (Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) '' Subtype.val ⁻¹' D = D := by
        rw [Subtype.image_preimage_val,inter_eq_right.mpr (connectedComponentIn_subset _ _)]
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hImage]
      exact hyD
    have hCC : IsClosed ((Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' D) := by
      have hEq := connectedComponentIn_eq_image hz
      change IsClosed ((Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹'
        connectedComponentIn Kᶜ (OrbitSurface.projection Γ z))
      rw [hEq,preimage_image_eq _ Subtype.val_injective]
      exact isClosed_connectedComponent
    have hyCC' : (⟨y,hyK⟩ : ↥(Kᶜ)) ∈ (Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' D :=
      hCC.closure_eq ▸ hyCC
    have hyV : y ∈ π '' V := hD.symm ▸ (show y ∈ D from hyCC')
    exact image_mono subset_closure hyV

/-- Every actual downstairs exterior component is hit by at least one
original indexed attaching circle's chosen full upstairs exterior. The
projection covers the whole specific component from that chosen lift. -/
theorem actual_ambient_exterior_component_has_catalogue_label
    {ι : Type} (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set (OrbitSurface Γ)) (hK : IsClosed K) (hNE : K.Nonempty)
    (z : ι → ℍ) (hz : ∀ i, OrbitSurface.projection Γ (z i) ∈ Kᶜ) (L : ι → Set ℍ)
    (hCover : frontier K ⊆ ⋃ i, OrbitSurface.projection Γ '' L i)
    (hLocal : ∀ i, ∀ a ∈ L i, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧
      O \ (OrbitSurface.projection Γ ⁻¹' K) ⊆
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ (z i))
    (p : OrbitSurface Γ) (hp : p ∈ Kᶜ) :
    ∃ i, OrbitSurface.projection Γ '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ (z i) =
      connectedComponentIn Kᶜ p := by
  let π := OrbitSurface.projection Γ
  let D := connectedComponentIn Kᶜ p
  have hq := OrbitSurface.isOpenQuotientMap_projection Γ
  let : ConnectedSpace ℍ := planeCoordinates.symm.surjective.connectedSpace planeCoordinates.symm.continuous
  let : ConnectedSpace (OrbitSurface Γ) := hq.surjective.connectedSpace hq.continuous
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) := hq.isQuotientMap.locallyPathConnectedSpace
  have hDO : IsOpen D := hK.isOpen_compl.connectedComponentIn
  have hDS : D ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hFrontD : (frontier D).Nonempty := by
    obtain ⟨k,hk⟩ := hNE
    refine nonempty_frontier_iff.mpr ⟨⟨p,mem_connectedComponentIn hp⟩,?_⟩
    intro h
    exact hDS (h.symm ▸ mem_univ k) hk
  obtain ⟨a,ha⟩ := hFrontD
  have haK : a ∈ K := by
    by_contra hn
    have haCC : (⟨a,hn⟩ : ↥(Kᶜ)) ∈ closure ((Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' D) := by
      have hEq : (Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) '' Subtype.val ⁻¹' D = D := by
        rw [Subtype.image_preimage_val,inter_eq_right.mpr hDS]
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hEq]
      exact ha.1
    have hCC : IsClosed ((Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' D) := by
      change IsClosed ((Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' connectedComponentIn Kᶜ p)
      rw [connectedComponentIn_eq_image hp,preimage_image_eq _ Subtype.val_injective]
      exact isClosed_connectedComponent
    have haD : (⟨a,hn⟩ : ↥(Kᶜ)) ∈ (Subtype.val : ↥(Kᶜ) → OrbitSurface Γ) ⁻¹' D :=
      hCC.closure_eq ▸ haCC
    exact ha.2 (hDO.interior_eq.symm ▸ (show a ∈ D from haD))
  have haF : a ∈ frontier K := by
    refine ⟨subset_closure haK,?_⟩
    intro haInt
    obtain ⟨b,hb,hbD⟩ := mem_closure_iff.mp ha.1 _ isOpen_interior haInt
    exact hDS hbD (interior_subset hb)
  obtain ⟨i,haI⟩ := mem_iUnion.mp (hCover haF)
  obtain ⟨x,hxL,hx⟩ := haI
  obtain ⟨O,hO,hxO,hOV⟩ := hLocal i x hxL
  obtain ⟨b,hbO,hbD⟩ := mem_closure_iff.mp ha.1 (π '' O) (hq.isOpenMap _ hO) ⟨x,hxO,hx⟩
  obtain ⟨y,hyO,hy⟩ := hbO
  have hyV : y ∈ connectedComponentIn (π ⁻¹' K)ᶜ (z i) := hOV ⟨hyO,fun hyK =>
    hDS hbD (hy ▸ (show π y ∈ K from hyK))⟩
  have hImage := ambient_orbit_exterior_image_eq_component Γ K hK (z i) (hz i)
  have hbV : b ∈ connectedComponentIn Kᶜ (π (z i)) := hImage ▸ ⟨y,hyV,hy⟩
  exact ⟨i,hImage.trans ((connectedComponentIn_eq hbV).trans (connectedComponentIn_eq hbD).symm)⟩

end WP.V5.Stage1.SupportRelativeCandidate
