import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreOldDomainPlacement
import Papers.WP.Proof.External.RelativeCompactSubsurfaceComplement

/-! Match the actual geodesic core wall loops with disjoint old frontier
circles. The old compact domain is placed by the physical funnel compression. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.Critical.ShortConfiguration.ClosedLoop
open WP.V5.Stage1.CorePI1 WP.V5.Stage1.SubsurfaceCandidate
open WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C₀ : Set ℍ)

local notation "Q" => OrbitSurface Γ
local notation "D" => imageDomain Γ C₀
local notation "S" => Space Γ C₀
local notation "ι" => orbitInclusion Γ C₀

/-- The genuine compact old domain surjects on the same complete cover.
Pushing its original frontier across the actual funnel collars supplies
the relative compact-subsurface theorem and an injection matching old loops. -/
theorem actual_core_boundary_loops_match_old_frontier
    (hFG : Γ.FG) (hNon : ¬ IsCyclic Γ)
    (hInv : Invariant Γ C₀) (hClosed : IsClosed C₀)
    (hConv : GeodesicallyConvex C₀) (hGeo : LocallyGeodesicBoundary C₀)
    (hArea : OrbitSurface.area Γ D ≠ ⊤)
    (hFrontier : IsCompact (frontier D)) (hB : IsCompact (boundary Γ C₀))
    (o : ℍ) (ho : o ∈ interior C₀)
    (b : ℕ) (eQ : (Fin b × LoopCircle) ≃ₜ physicalBoundary Γ C₀)
    (U : Set Q) (hU : IsOpen U) (hReg : interior (closure U) = U)
    (hK : IsCompact (closure U)) [PathConnectedSpace (closure U)]
    (x : closure U)
    (hPi : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(closure U,Q)) x))
    (k : ℕ) (eU : (Fin k × LoopCircle) ≃ₜ frontier U) :
    ∃ m : Fin b ↪ Fin k, ∀ j,
      (postcompose (boundaryCircleLoop eQ j) ι).UnorientedFreelyHomotopic
        (boundaryCircleLoop eU (m j)) := by
  let P := actualCoreOldDomainPlacement Γ C₀ hInv hClosed hConv hGeo hB o ho U hU hReg hK x hPi
  let F := P.map
  let H := P.homotopy
  let K := F '' closure U
  let EK := P.embedding.isEmbedding.homeomorphImage (closure U)
  let eK := P.frontierCoordinates Γ C₀ eU
  let : PathConnectedSpace K := EK.surjective.pathConnectedSpace EK.continuous
  have hGiven := WP.V5.Stage1.SupportRelativeClassical.compact_subsurface_relative_exterior.1
    Γ hFG hNon C₀ hInv hClosed hConv ⟨o,ho⟩ hGeo hArea hFrontier b eQ
    K P.compact P.regular P.inside k eK (EK x) P.pi1_surjective
  obtain ⟨m,hm⟩ := hGiven.2
  refine ⟨m,fun i => ?_⟩
  let old := boundaryCircleLoop eU (m i)
  let moved := boundaryCircleLoop eK (m i)
  have hMoved (t : unitInterval) : ((ι) (moved.map t)) = (F (old.map t)).val := rfl
  have hTransport : old.FreelyHomotopic (postcompose moved ι) := by
    refine ⟨{
      toFun := fun p => H (p.1,old.map p.2)
      continuous_toFun := H.continuous_toFun.comp (continuous_fst.prodMk
        (old.map.continuous.comp continuous_snd))
      map_zero_left := fun t => H.apply_zero (old.map t)
      map_one_left := fun t => (H.apply_one (old.map t)).trans (hMoved t).symm
      prop' := fun t => congrArg (fun y => H (t,y)) old.closed }⟩
  have hMapped : (postcompose (boundaryCircleLoop eQ i) ι).UnorientedFreelyHomotopic
      (postcompose moved ι) := by
    rcases hm i with h | h
    · exact Or.inl (ClosedLoop.homotopy_postcompose h ι)
    · exact Or.inr (ClosedLoop.homotopy_postcompose h ι)
  exact ClosedLoop.unoriented_trans hMapped (Or.inl (ClosedLoop.homotopy_symm hTransport))

end WP.V5.Local.ConformalWitness.AnchoredHull
