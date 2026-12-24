import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreFunnelCompression
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreInteriorLoops
import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.ActualAtlas
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.Definitions

/-! The actual compression of the old compact domain through the
funnel collars, used for the wall and peripheral attachments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.CorePI1 WP.V5.Stage1.SubsurfaceCandidate
open WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.Geometry.HyperbolicModel ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ)

local notation "Q" => OrbitSurface Γ
local notation "D" => imageDomain Γ C
local notation "S" => Space Γ C

/-- Concrete compact domain and old frontier transport in the same
convex core. Its map is the restriction of the actual funnel compression. -/
structure ActualCoreOldDomainPlacement (U : Set Q) (x : closure U) where
  map : C(Q, S)
  embedding : IsOpenEmbedding map
  homotopy : ContinuousMap.Homotopy (ContinuousMap.id Q)
    ⟨fun q => (map q).val, continuous_subtype_val.comp map.continuous⟩
  compact : IsCompact (map '' closure U)
  regular : closure (interior (map '' closure U)) = map '' closure U
  inside : map '' closure U ⊆ surfaceInterior Γ C
  frontier : frontier (map '' closure U) = map '' frontier U
  pi1_surjective : Function.Surjective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C((map '' closure U), S))
      ((embedding.isEmbedding.homeomorphImage (closure U)) x))

/-- The actual compression and old frontier correspondence are constructed
before any choice of an original wall or parabolic deck endpoint. -/
def actualCoreOldDomainPlacement
    (hInv : Invariant Γ C) (hC : IsClosed C) (hConv : GeodesicallyConvex C)
    (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C))
    (o : ℍ) (ho : o ∈ interior C)
    (U : Set Q) (hU : IsOpen U) (hReg : interior (closure U) = U)
    (hK : IsCompact (closure U)) (x : closure U)
    (hPi : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(closure U, Q)) x)) :
    ActualCoreOldDomainPlacement Γ C U x := by
  let E₀ := exists_actual_core_funnel_compression Γ C hInv hC hConv hGeo hB o ho
  let e := E₀.choose
  let H := Classical.choice E₀.choose_spec
  let j : C(interior D, S) :=
    ⟨regionInteriorInclusion D, (regionInteriorInclusion_isOpenEmbedding D).continuous⟩
  let F : C(Q, S) := j.comp ⟨e, e.continuous⟩
  have hF : IsOpenEmbedding F := (regionInteriorInclusion_isOpenEmbedding D).comp e.isOpenEmbedding
  let K := F '' closure U
  let EK := hF.isEmbedding.homeomorphImage (closure U)
  have hKC : IsCompact K := hK.image F.continuous
  have hInside : K ⊆ surfaceInterior Γ C := by
    rintro _ ⟨w, _, rfl⟩
    exact (e w).property
  have hKClosure : closure (F '' U) = K := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hKC.isClosed
    · exact image_closure_subset_closure_image F.continuous
  have hKInterior : interior K = F '' U := by
    apply Subset.antisymm
    · rintro z hz
      obtain ⟨w, hw, rfl⟩ := interior_subset hz
      refine ⟨w, ?_, rfl⟩
      rw [← hReg]
      have hw' : w ∈ F ⁻¹' interior K := hz
      rw [hF.isOpenMap.preimage_interior_eq_interior_preimage F.continuous] at hw'
      have heq : F ⁻¹' K = closure U := preimage_image_eq _ hF.injective
      rwa [heq] at hw'
    · exact interior_maximal (image_mono subset_closure) (hF.isOpenMap _ hU)
  have hKReg : closure (interior K) = K := by rw [hKInterior, hKClosure]
  have hKFront : frontier K = F '' frontier U := by
    rw [frontier, hKInterior, hKC.isClosed.closure_eq, hU.frontier_eq, ← Set.image_sdiff hF.injective]

  let G := e.trans (Homeomorph.setCongr (actual_core_interior_image_eq Γ C hInv)).symm
  have hAll (q : Q) : Function.Surjective (FundamentalGroup.map F q) := by
    have hEq : F = (coreInteriorInclusion Γ C).comp (⟨G, G.continuous⟩ : C(Q, Space Γ (interior C))) := rfl
    rw [hEq, pi1_map_comp]
    exact (actual_core_interior_pi1_bijective Γ C hInv hConv (G q)).2.comp
      (pi1_map_homeomorph_bijective G q).2
  let iK : C(K, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let iU : C(closure U, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  have hComp : Function.Surjective (FundamentalGroup.map (F.comp iU) x) := by
    rw [pi1_map_comp]
    exact (hAll x.val).comp hPi
  have hKPi : Function.Surjective (FundamentalGroup.map iK (EK x)) := by
    have hEq : F.comp iU = iK.comp (⟨EK, EK.continuous⟩ : C(closure U, K)) := rfl
    rw [hEq, pi1_map_comp] at hComp
    intro y
    obtain ⟨u, hu⟩ := hComp y
    exact ⟨FundamentalGroup.map (⟨EK, EK.continuous⟩ : C(closure U, K)) x u, hu⟩
  exact ⟨F, hF, H, hKC, hKReg, hInside, hKFront, hKPi⟩

/-- The closed compressed region has exactly the original indexed circles. -/
def ActualCoreOldDomainPlacement.frontierCoordinates {U : Set Q} {x : closure U}
    (P : ActualCoreOldDomainPlacement Γ C U x)
    {k : ℕ} (eU : (Fin k × LoopCircle) ≃ₜ _root_.frontier U) :
    (Fin k × LoopCircle) ≃ₜ _root_.frontier (P.map '' closure U) :=
  eU.trans ((P.embedding.isEmbedding.homeomorphImage (_root_.frontier U)).trans
    (Homeomorph.setCongr P.frontier.symm))

end WP.V5.Local.ConformalWitness.AnchoredHull
