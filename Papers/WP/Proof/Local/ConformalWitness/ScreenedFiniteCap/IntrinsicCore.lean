import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelInfiniteArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeSideReconstruction
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

/-! The actual closed finite separating cap is the exact convex core
of its intrinsic side group on the same lifts and with the same metric. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.BallBorel WP.V5.Local.CoreCover WP.V5.Stage1
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "slArea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

private theorem finite_enlarged_region_eq_core
    (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (K C : Set ℍ) (hInvK : Invariant G K) (hK : IsClosed K)
    (hKConv : GeodesicallyConvex K) (hKGeo : LocallyGeodesicBoundary K)
    (hKB : IsCompact (boundary G K)) (o : ℍ) (ho : o ∈ interior K)
    (hC : IsClosed C) (hKC : K ⊆ C) (hFront : frontier C ⊆ K)
    (hFinite : slArea G (imageDomain G C) ≠ ⊤) : C = K := by
  apply Subset.antisymm _ hKC
  intro z hz
  by_contra hzK
  let O := connectedComponentIn Kᶜ z
  have hzI : z ∈ interior C := by
    by_contra hn
    exact hzK (hFront ⟨hC.closure_eq.symm ▸ hz, hn⟩)
  have hO : O ⊆ interior C := by
    have hCover : O ⊆ interior C ∪ Cᶜ := by
      intro y hy
      by_cases hyC : y ∈ C
      · left
        by_contra hn
        exact (connectedComponentIn_subset _ _ hy) (hFront ⟨hC.closure_eq.symm ▸ hyC, hn⟩)
      · exact Or.inr hyC
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hC.isOpen_compl (Set.disjoint_left.mpr fun _ hI hO => hO (interior_subset hI))
      hCover ⟨z, mem_connectedComponentIn hzK, hzI⟩
  let F := connectedComponentIn (imageDomain G K)ᶜ (slProjection G z)
  have hF := actual_exterior_lift_component G K hInvK z hzK
  have hzF : slProjection G z ∈ F := mem_connectedComponentIn (by
    intro h
    apply hzK
    rw [← preimage_imageDomain G K hInvK]
    exact h)
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (SLOrbit G) :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.isOpenQuotientMap_projection G).isQuotientMap.locallyPathConnectedSpace
  have hFOpen : IsOpen F := (imageDomain_closed G K hInvK hK).isOpen_compl.connectedComponentIn
  let : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.mp
    (hFOpen.isConnected_iff_isPathConnected.mp ⟨⟨_, hzF⟩, isPreconnected_connectedComponentIn⟩)
  have hImg : F = slProjection G '' O := by
    have he := component_image_eq_region G F z hzF
    change slProjection G '' connectedComponentIn (slProjection G ⁻¹' F) z = F at he
    rw [hF] at he
    exact he.symm
  have hSub : F ⊆ imageDomain G C := by
    rw [hImg]
    exact image_mono (hO.trans interior_subset)
  have hBound := (measure_mono (μ := slArea G) hSub).trans_lt (lt_top_iff_ne_top.mpr hFinite)
  rw [show F = connectedComponentIn (imageDomain G K)ᶜ (slProjection G z) from rfl,
    actual_core_exterior_component_area_eq_top G K hInvK hK hKConv hKGeo hKB o ho z hzK] at hBound
  exact lt_irrefl _ hBound

private theorem side_psl_smul_closure (p : WaistSideRoot) (g : Deck (waistSideGroup p))
    {z : ℍ} (hz : z ∈ closure (waistLiftSide p)) : (g : PSL2) • z ∈ closure (waistLiftSide p) := by
  obtain ⟨b, hb, he⟩ : (g : PSL2) ∈ waistSideStabilizer p := g.property
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul ((b : Deck p.val.1.1) : PSL2)
  have hB : e '' waistLiftSide p = waistLiftSide p := hb
  have hCl : e '' closure (waistLiftSide p) = closure (waistLiftSide p) := by
    rw [e.image_closure, hB]
  rw [← he, ← hCl]
  exact mem_image_of_mem e hz

/-- The native cap closes to the exact original convex hull of the axes
of its own stabilizer. No new end, larger side, or auxiliary perimeter
comparison is assumed. -/
theorem finite_separating_cap_eq_intrinsic_core
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (lH : SL2Lift (Deck (waistSideGroup p)))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (y : SLOrbit l.group) (hy : y ∉ slProjection l.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y)
    (hFG : (waistSideGroup p).val.group.FG) (hNC : ¬IsCyclic (Deck (waistSideGroup p)))
    (hFinite : let := CoherentLift.lift_discrete (Deck (waistSideGroup p)) lH
               let := CoherentLift.native_free_of_torsionFree (Deck (waistSideGroup p)) (waistSideGroup p).property.2
               let := CoherentLift.lift_free (Deck (waistSideGroup p)) lH
               slArea lH.group (imageDomain lH.group (closure (waistLiftSide p))) ≠ ⊤) :
    closure (waistLiftSide p) = coreDomain (waistSideGroup p).val.group := by
  let H := waistSideGroup p
  let C := closure (waistLiftSide p)
  let K := coreDomain H.val.group
  let : DiscreteTopology (Deck H) := H.property.1
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let : DiscreteTopology lH.group := CoherentLift.lift_discrete (Deck H) lH
  let : IsCancelSMul lH.group ℍ := CoherentLift.lift_free (Deck H) lH
  obtain ⟨q, hQ, _, _, hpH, hsH, _, _, _, hSide, _, _⟩ :=
    native_separating_waist_reconstructed_in_subgroup p l hp hs y hy hSep H
      (waistSideStabilizer_le p) le_rfl
  let lQ : SL2Lift (Deck q.val.1.1) := hQ.symm ▸ lH
  have hpQ : IsPrimitiveIn q.val.1.1.val.group q.val.1.2 := by rw [hQ]; exact hpH
  have hsQ : hasSimpleWaistTrace q.val.1.1 q.val.1.2 := by rw [hQ]; exact hsH
  obtain ⟨hConvQ, hFrontQ⟩ := native_waistLift_closed_geometry q lQ hpQ hsQ
  have hConv : GeodesicallyConvex C := by rw [hSide] at hConvQ; exact hConvQ
  have hFront : frontier C ⊆ K := by
    rw [hSide, hQ] at hFrontQ
    intro z hz
    obtain ⟨g, u, hu, rfl⟩ := mem_iUnion.mp (hFrontQ hz)
    have hAxis : u ∈ axialUnion H.val.group :=
      mem_iUnion.mpr ⟨⟨q.val.1.2, hpH.1⟩, mem_iUnion.mpr ⟨q.property.2.1, hu⟩⟩
    exact hull_contains _ (WP.V5.Stage1.FGCore.axialUnion_invariant H.val.group g u hAxis)
  have hKC : K ⊆ C :=
    coreDomain_subset_invariant_convex H.val.group C isClosed_closure hConv
      ⟨p.val.2, subset_closure (mem_connectedComponentIn p.property.2.2)⟩
      (fun g _ hz => side_psl_smul_closure p g hz)
  have hInv : Invariant lH.group K := WP.V5.Stage1.FGCore.core_invariant H.val.group lH
  have hK : IsClosed K := coreDomain_closed H.val.group
  obtain ⟨⟨o, ho⟩, hGeo, _, hF⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry H.val.group lH hFG hNC
  have hImage : slProjection lH.group '' frontier K = frontier (imageDomain lH.group K) := by
    rw [← preimage_frontier lH.group K hInv,
      Set.image_preimage_eq _ (WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective lH.group)]
  rw [hImage] at hF
  let : CompactSpace (frontier (imageDomain lH.group K)) := isCompact_iff_compactSpace.mp hF
  let e := boundaryAmbientHomeomorph lH.group K hInv hK
  have hB : IsCompact (boundary lH.group K) := by
    apply isCompact_iff_compactSpace.mpr
    exact ⟨by rw [← Set.range_eq_univ.mpr e.symm.surjective, ← Set.image_univ]
              exact isCompact_univ.image e.symm.continuous⟩
  exact finite_enlarged_region_eq_core lH.group K C hInv hK (coreDomain_convex H.val.group)
    hGeo hB o ho isClosed_closure hKC hFront hFinite

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
