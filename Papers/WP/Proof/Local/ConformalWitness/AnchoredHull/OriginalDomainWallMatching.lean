import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreOldLoopMatching
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainFundamentalGroup
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainHalfAtlas
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.InclusionCharts

/-! The compact domain, its full original frontier and the free-homotopy
matching all use the one actual monodromy cover of the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

open Set Topology Filter
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicCusps
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.Critical.ShortConfiguration.ClosedLoop
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.SubsurfaceCandidate WP.V5.Stage1.CorePI1

private def sigmaBoundaryProduct (k : ℕ) :
    (Σ _ : Fin k, AddCircle (1 : ℝ)) ≃ₜ Fin k × AddCircle (1 : ℝ) := by
  let A := AddCircle (1 : ℝ)
  let e := Equiv.sigmaEquivProd (Fin k) A
  have he : Continuous e := continuous_sigma fun _ => continuous_const.prodMk continuous_id
  have heO : IsOpenMap e := by
    intro V hV
    have h : e '' V = ⋃ i : Fin k, ({i} : Set (Fin k)) ×ˢ (Sigma.mk i ⁻¹' V) := by
      ext q
      rcases q with ⟨i,z⟩
      constructor
      · rintro ⟨⟨j,w⟩,hw,hevw⟩
        change (j,w) = (i,z) at hevw
        injection hevw with hj hw'
        subst i
        subst z
        exact mem_iUnion.mpr ⟨j,mem_singleton j,hw⟩
      · intro hx
        obtain ⟨j,hj,hz⟩ := mem_iUnion.mp hx
        have heq : i = j := hj
        subst i
        exact ⟨⟨j,z⟩,hz,rfl⟩
    rw [h]
    exact isOpen_iUnion fun i =>
      (isOpen_discrete ({i} : Set (Fin k))).prod (hV.preimage continuous_sigmaMk)
  exact e.toHomeomorphOfContinuousOpen he heO

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (Ω : Set (OrbitSurface Δ)) [PathConnectedSpace Ω] (x : ℍ)
  (C₀ : Set ℍ)

local notation "π" => OrbitSurface.projection Δ
local notation "K" => componentGroup Δ Ω x
local notation "W" => connectedComponentIn (π ⁻¹' Ω) x
local notation "U" => OrbitSurface.projection K '' W
local notation "I" => SubgroupLoops.inclusion K Δ (componentGroup_le Δ Ω x)
local instance : DiscreteTopology K := SubgroupLoops.discrete_of_le K Δ (componentGroup_le Δ Ω x)
local instance : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Δ (componentGroup_le Δ Ω x)

private theorem actual_old_lift_regular
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hK : IsCompact (closure Ω))
    (hSigned : HasTopologicalSignedBoundary Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    IsOpen U ∧ interior (closure U) = U := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have hU : IsOpen U := (OrbitSurface.isOpenQuotientMap_projection K).isOpenMap _
    (hΩ.preimage (OrbitSurface.continuous_projection Δ)).connectedComponentIn
  refine ⟨hU, Subset.antisymm ?_ (interior_maximal subset_closure hU)⟩
  have hj := (WP.V5.Stage1.CyclicFrontier.inclusion_isLocalHomeomorph
    K Δ (componentGroup_le Δ Ω x)).isOpenMap
  intro q hq
  have hqΩ := hj.image_interior_subset (closure U) (mem_image_of_mem I hq)
  rw [actual_original_domain_closure_image Δ Ω x hΩ hx hK hNear,
    actual_domain_interior_closure_of_signed_boundary Ω hΩ hSigned] at hqΩ
  have hmem : I q ∈ I '' U := (inclusion_image_component_eq_region Δ Ω x hx).symm ▸ hqΩ
  obtain ⟨p,hp,he⟩ := hmem
  have hEq := actual_original_domain_closure_injOn Δ Ω x hΩ hNear
    (subset_closure hp) (interior_subset hq) he
  exact hEq ▸ hp

/-- All original native core boundary classes are represented by distinct
whole original simple frontier loops, in the same original ambient surface. -/
theorem actual_original_domain_wall_loop_matching_of_signed_boundary
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hK : IsCompact (closure Ω))
    (hSigned : HasTopologicalSignedBoundary Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hNon : ¬ IsCyclic K)
    (hInv : Invariant K C₀) (hClosed : IsClosed C₀)
    (hConv : GeodesicallyConvex C₀) (hGeo : LocallyGeodesicBoundary C₀)
    (hArea : OrbitSurface.area K (imageDomain K C₀) ≠ ⊤)
    (hFrontier : IsCompact (frontier (imageDomain K C₀)))
    (hB : IsCompact (boundary K C₀)) (o : ℍ) (ho : o ∈ interior C₀)
    (b : ℕ) (eQ : (Fin b × LoopCircle) ≃ₜ physicalBoundary K C₀) :
    ∃ f : Fin b → ClosedLoop (OrbitSurface Δ),
      (∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
        (postcompose (postcompose (boundaryCircleLoop eQ i) (orbitInclusion K C₀)) I).UnorientedFreelyHomotopic (f i)) ∧
      Pairwise (fun i j => Disjoint (f i).trace (f j).trace) := by
  let hFG := actual_original_domain_stabilizer_fg Δ Ω x hΩ hx hK hNear
  let hUCompact := actual_original_domain_lift_closure_compact Δ Ω x hΩ hx hK hNear
  obtain ⟨hU,hReg⟩ := actual_old_lift_regular Δ Ω x hΩ hx hK hSigned hNear
  let E := actual_original_domain_closure_homeomorph Δ Ω x hΩ hx hK hNear
  let : LocallyPathConnectedSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (EuclideanHalfSpace 2) :=
    normalFirstHalfPlane.locallyPathConnectedSpace
  let := actualSignedDomainHalfAtlas Δ Ω hΩ hSigned
  let : LocallyPathConnectedSpace (closure Ω) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) (closure Ω)
  have hConn := (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace Ω)).isConnected.closure
  let : ConnectedSpace (closure Ω) := isConnected_iff_connectedSpace.mp hConn
  let : PathConnectedSpace (closure Ω) :=
    pathConnectedSpace_iff_univ.mpr (isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ)
  let : PathConnectedSpace (closure U) := E.symm.surjective.pathConnectedSpace E.symm.continuous
  obtain ⟨k,⟨e0⟩⟩ := actual_lifted_domain_frontier_circles_of_signed_boundary Δ Ω x hΩ hx hSigned hK hNear
  let eU : (Fin k × LoopCircle) ≃ₜ frontier U :=
    (Homeomorph.prodCongr (Homeomorph.refl (Fin k)) loopCircleHomeomorphAddCircle).trans
      ((sigmaBoundaryProduct k).symm.trans e0)
  let base : closure U :=
    ⟨OrbitSurface.projection K x,subset_closure (mem_image_of_mem _ (mem_connectedComponentIn hx))⟩
  have hPi := actual_original_domain_closure_inclusion_pi1_surjective Δ Ω x hΩ hx
  obtain ⟨m,hm⟩ := actual_core_boundary_loops_match_old_frontier K C₀ hFG hNon
    hInv hClosed hConv hGeo hArea hFrontier hB o ho b eQ U hU hReg hUCompact base hPi k eU
  let f (i : Fin b) := postcompose (boundaryCircleLoop eU (m i)) I
  have hImage := actual_original_domain_frontier_image Δ Ω x hΩ hx hK hNear
  have hInject := (actual_original_domain_closure_injOn Δ Ω x hΩ hNear).mono frontier_subset_closure
  refine ⟨f, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht he
      let p := eU (m i, Quot.mk loopCircleEndpoint s)
      let q := eU (m i, Quot.mk loopCircleEndpoint t)
      have heq : p = q := Subtype.ext (hInject p.property q.property he)
      exact loopCircle_mk_injOn hs ht (congrArg Prod.snd (eU.injective heq))
    · rintro _ ⟨t,rfl⟩
      exact hImage ▸ mem_image_of_mem I (eU (m i, Quot.mk loopCircleEndpoint t)).property
    · rcases hm i with h|h
      · exact Or.inl (ClosedLoop.homotopy_postcompose h I)
      · exact Or.inr (ClosedLoop.homotopy_postcompose h I)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s,hs⟩ ⟨t,ht⟩
    let p := eU (m i, Quot.mk loopCircleEndpoint s)
    let q := eU (m j, Quot.mk loopCircleEndpoint t)
    have heq : p = q := Subtype.ext (hInject p.property q.property (hs.trans ht.symm))
    exact hij (m.injective (congrArg Prod.fst (eU.injective heq)))

/-- In a smooth domain the signed charts and their local slices come
from the original native defining functions. -/
theorem actual_original_domain_wall_loop_matching
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hK : IsCompact (closure Ω))
    (hSmooth : HasNativeSmoothBoundary Δ Ω) (hNon : ¬ IsCyclic K)
    (hInv : Invariant K C₀) (hClosed : IsClosed C₀)
    (hConv : GeodesicallyConvex C₀) (hGeo : LocallyGeodesicBoundary C₀)
    (hArea : OrbitSurface.area K (imageDomain K C₀) ≠ ⊤)
    (hFrontier : IsCompact (frontier (imageDomain K C₀)))
    (hB : IsCompact (boundary K C₀)) (o : ℍ) (ho : o ∈ interior C₀)
    (b : ℕ) (eQ : (Fin b × LoopCircle) ≃ₜ physicalBoundary K C₀) :
    ∃ f : Fin b → ClosedLoop (OrbitSurface Δ),
      (∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
        (postcompose (postcompose (boundaryCircleLoop eQ i) (orbitInclusion K C₀)) I).UnorientedFreelyHomotopic (f i)) ∧
      Pairwise (fun i j => Disjoint (f i).trace (f j).trace) :=
  actual_original_domain_wall_loop_matching_of_signed_boundary Δ Ω x C₀ hΩ hx hK
    (actual_smooth_domain_signed_boundary Δ Ω hSmooth)
    (actual_smooth_domain_preconnected_boundary_slices Δ Ω hSmooth)
    hNon hInv hClosed hConv hGeo hArea hFrontier hB o ho b eQ

/-- The actual old lifted domain and its entire finite original frontier,
with one fixed indexing before either wall or cusp matching. -/
theorem original_lifted_domain_whole_frontier_coordinates
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hK : IsCompact (closure Ω))
    (hSigned : HasTopologicalSignedBoundary Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    IsOpen U ∧ interior (closure U) = U ∧
      ∃ k : ℕ, ∃ eU : (Fin k × LoopCircle) ≃ₜ frontier U,
        let f (i : Fin k) := postcompose (boundaryCircleLoop eU i) I
        (∀ i, (f i).Simple) ∧ Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
          frontier Ω = ⋃ i, (f i).trace := by
  obtain ⟨hU, hReg⟩ := actual_old_lift_regular Δ Ω x hΩ hx hK hSigned hNear
  obtain ⟨k, ⟨e₀⟩⟩ := actual_lifted_domain_frontier_circles_of_signed_boundary Δ Ω x hΩ hx hSigned hK hNear
  let eU : (Fin k × LoopCircle) ≃ₜ frontier U :=
    (Homeomorph.prodCongr (Homeomorph.refl (Fin k)) loopCircleHomeomorphAddCircle).trans
      ((sigmaBoundaryProduct k).symm.trans e₀)
  let f (i : Fin k) := postcompose (boundaryCircleLoop eU i) I
  have hImage := actual_original_domain_frontier_image Δ Ω x hΩ hx hK hNear
  have hInject := (actual_original_domain_closure_injOn Δ Ω x hΩ hNear).mono frontier_subset_closure
  refine ⟨hU, hReg, k, eU, ?_, ?_, ?_⟩
  · intro i s hs t ht he
    let p := eU (i, Quot.mk loopCircleEndpoint s)
    let q := eU (i, Quot.mk loopCircleEndpoint t)
    have heq : p = q := Subtype.ext (hInject p.property q.property he)
    exact loopCircle_mk_injOn hs ht (congrArg Prod.snd (eU.injective heq))
  · intro i j hne
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs⟩ ⟨t, ht⟩
    let p := eU (i, Quot.mk loopCircleEndpoint s)
    let q := eU (j, Quot.mk loopCircleEndpoint t)
    have heq : p = q := Subtype.ext (hInject p.property q.property (hs.trans ht.symm))
    exact hne (congrArg Prod.fst (eU.injective heq))
  · rw [← hImage]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨⟨i, y⟩, hEq⟩ := eU.surjective ⟨p, hp⟩
      obtain ⟨t, rfl⟩ := Quot.exists_rep y
      exact mem_iUnion.mpr ⟨i, t, congrArg (fun p : frontier U => I p.val) hEq⟩
    · intro h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp h
      exact mem_image_of_mem I (eU (i, Quot.mk loopCircleEndpoint t)).property

end WP.V5.Local.ConformalWitness.AnchoredHull
