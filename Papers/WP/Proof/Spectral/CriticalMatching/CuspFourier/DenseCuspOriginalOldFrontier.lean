import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspRelativeEndTransport
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainWallMatching

/-! One actual old catalogue on the original smooth domain carries all
parabolic returns of its genuine monodromy subgroup. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel ConvexDomain Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CorePI1
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.SubsurfaceCandidate WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Local.ConformalWitness.AnchoredHull WP.Critical.ShortConfiguration.ClosedLoop

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (Ω : Set (OrbitSurface Δ)) [PathConnectedSpace Ω] (x : ℍ)
local notation "Q" => OrbitSurface Δ
local notation "π" => OrbitSurface.projection Δ
local notation "J" => componentGroup Δ Ω x
local notation "JK" => componentGroup_le Δ Ω x
local notation "W" => connectedComponentIn (π ⁻¹' Ω) x

local instance oldCuspDeckDiscrete : DiscreteTopology J := SubgroupLoops.discrete_of_le J Δ JK
local instance oldCuspDeckFree : IsCancelSMul J ℍ := SubgroupLoops.free_of_le J Δ JK

local notation "πJ" => OrbitSurface.projection J
local notation "U" => πJ '' W
local notation "ι" => SubgroupLoops.inclusion J Δ JK

/-- Construct the complete original old-circle family before all geometric
labels. Every actual parabolic monodromy of this domain is a power of one
whole old boundary in this very family. The other family members remain
available for the geodesic charge. -/
theorem actual_original_domain_old_parabolic_circle_catalogue
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hK : IsCompact (closure Ω))
    (hSmooth : HasNativeSmoothBoundary Δ Ω)
    (C : Set ℍ) (hInv : Invariant J C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (hGeo : LocallyGeodesicBoundary C) (hNon : ¬ IsCyclic J)
    (hArea : OrbitSurface.area J (imageDomain J C) ≠ ⊤)
    (hFront : IsCompact (frontier (imageDomain J C)))
    (hB : IsCompact (boundary J C)) (o : ℍ) (ho : o ∈ interior C)
    (r : ℕ) (eQ : (Fin r × LoopCircle) ≃ₜ physicalBoundary J C) :
    ∃ k : ℕ, ∃ f : Fin k → ClosedLoop Q,
      (∀ i, (f i).Simple) ∧ Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
      frontier Ω = (⋃ i, (f i).trace) ∧
      (∃ m : Fin r ↪ Fin k, ∀ i,
        (postcompose (postcompose (boundaryCircleLoop eQ i) (orbitInclusion J C)) ι).UnorientedFreelyHomotopic
          (f (m i))) ∧
      ∀ (b : J), b ≠ 1 → |Matrix.trace (b : SL(2, ℝ)).val| = 2 →
        ∃ (i : Fin k) (F : C(unitInterval, ℍ)) (a : J) (n : ℤ),
          (π ∘ F = (f i).map) ∧ F 1 = (a : SL(2, ℝ)) • F 0 ∧ a ^ n = b := by
  let hSigned := actual_smooth_domain_signed_boundary Δ Ω hSmooth
  let hNear := actual_smooth_domain_preconnected_boundary_slices Δ Ω hSmooth
  have hFG := actual_original_domain_stabilizer_fg Δ Ω x hΩ hx hK hNear
  have hUCompact := actual_original_domain_lift_closure_compact Δ Ω x hΩ hx hK hNear
  obtain ⟨hU, hReg, k, eU, hf, hd, hFrontΩ⟩ :=
    original_lifted_domain_whole_frontier_coordinates Δ Ω x hΩ hx hK hSigned hNear
  let f (i : Fin k) := WP.Critical.ShortConfiguration.ClosedLoop.postcompose (boundaryCircleLoop eU i) ι
  let E := actual_original_domain_closure_homeomorph Δ Ω x hΩ hx hK hNear
  let : LocallyPathConnectedSpace (Ici (0 : ℝ)) := (convex_Ici (0 : ℝ)).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (EuclideanHalfSpace 2) := normalFirstHalfPlane.locallyPathConnectedSpace
  let := actualSignedDomainHalfAtlas Δ Ω hΩ hSigned
  let : LocallyPathConnectedSpace (closure Ω) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) (closure Ω)
  have hConn := (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace Ω)).isConnected.closure
  let : ConnectedSpace (closure Ω) := isConnected_iff_connectedSpace.mp hConn
  let : PathConnectedSpace (closure Ω) :=
    pathConnectedSpace_iff_univ.mpr (isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ)
  let : PathConnectedSpace (closure U) := E.symm.surjective.pathConnectedSpace E.symm.continuous
  let base : closure U := ⟨πJ x, subset_closure (mem_image_of_mem πJ (mem_connectedComponentIn hx))⟩
  have hPi := actual_original_domain_closure_inclusion_pi1_surjective Δ Ω x hΩ hx
  obtain ⟨m, hm⟩ := actual_core_boundary_loops_match_old_frontier J C hFG hNon hInv hClosed hConv
    hGeo hArea hFront hB o ho r eQ U hU hReg hUCompact base hPi k eU
  refine ⟨k, f, hf, hd, hFrontΩ, ⟨m, ?_⟩, fun b hb hPar => ?_⟩
  · intro i
    rcases hm i with hh | hh
    · exact Or.inl (homotopy_postcompose hh ι)
    · exact Or.inr (homotopy_postcompose hh ι)
  · obtain ⟨i, F, a, n, hF, hEnd, hPow⟩ := actual_old_frontier_lift_realizes_core_parabolic J C
      hInv hClosed hConv hGeo hB o ho hFG hNon hArea hFront r eQ U hU hReg hUCompact
      base hPi k eU b hb hPar
    exact ⟨i, F, a, n, funext (fun t => congrArg ι (congrFun hF t)), hEnd, hPow⟩

end WP.V5.Stage1.DenseCuspZero
