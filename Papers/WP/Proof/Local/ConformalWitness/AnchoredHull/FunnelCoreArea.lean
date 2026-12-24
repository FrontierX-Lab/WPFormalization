import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelWallModel
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

/-! Summing the old-area bounds over the genuine exterior components of
the actual convex hull. Every point of the old frontier is used at most once. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The deterministic exterior-area estimate of (X.5) on the actual
quotient by the hull subgroup. The only boundary charged is the frontier
of the original region. Its local finiteness is measured in the upstairs
physical metric, which allows the area estimate for general smooth cuts. -/
theorem actual_core_exterior_area_le_original_frontier
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (Ω : Set (OrbitSurface Γ)) (hΩ : MeasurableSet Ω)
    (hFinite : OrbitSurface.area Γ Ω ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) < ⊤) :
    OrbitSurface.area Γ (Ω \ imageDomain Γ C) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let U := (imageDomain Γ C)ᶜ
  have hU : IsOpen U := (imageDomain_closed Γ C hInv hc).isOpen_compl
  let F (q : U) := connectedComponentIn U q.val
  let family : Set (Set (OrbitSurface Γ)) := range F
  have hSub (A : family) : A.val ⊆ U := by
    obtain ⟨q, hq⟩ := A.property
    rw [← hq]
    exact connectedComponentIn_subset _ _
  have hOpen (A : family) : IsOpen A.val := by
    obtain ⟨q, hq⟩ := A.property
    rw [← hq]
    exact hU.connectedComponentIn
  have hNon (A : family) : A.val.Nonempty := by
    obtain ⟨q, hq⟩ := A.property
    rw [← hq]
    exact ⟨q.val, mem_connectedComponentIn q.property⟩
  have hDis : Pairwise (fun A B : family => Disjoint A.val B.val) := by
    rintro A B hne
    refine Set.disjoint_left.mpr fun z hzA hzB => hne (Subtype.ext ?_)
    obtain ⟨a, ha⟩ := A.property
    obtain ⟨b, hb⟩ := B.property
    have hzA' : z ∈ F a := ha.symm ▸ hzA
    have hzB' : z ∈ F b := hb.symm ▸ hzB
    have hza : F a = connectedComponentIn U z := connectedComponentIn_eq hzA'
    have hzb : F b = connectedComponentIn U z := connectedComponentIn_eq hzB'
    exact ha.symm.trans (hza.trans (hzb.symm.trans hb))
  let : Countable family := hDis.countable_of_isOpen_disjoint hOpen hNon
  have hBound (A : family) : OrbitSurface.area Γ (Ω ∩ A.val) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω ∩ A.val) := by
    obtain ⟨⟨q, hqU⟩, hq⟩ := A.property
    rw [← hq]
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ q
    have hxC : x ∉ C := by
      change x ∈ OrbitSurface.projection Γ ⁻¹' (imageDomain Γ C)ᶜ at hqU
      have hh : x ∈ OrbitSurface.projection Γ ⁻¹' (imageDomain Γ C)ᶜ := hqU
      rwa [preimage_compl, preimage_imageDomain Γ C hInv] at hh
    have hxF : OrbitSurface.projection Γ x ∈ F ⟨_, hqU⟩ := mem_connectedComponentIn hqU
    let : PathConnectedSpace (F ⟨_, hqU⟩) := isPathConnected_iff_pathConnectedSpace.mp
      ((hU.connectedComponentIn).isConnected_iff_isPathConnected.mp
        ⟨⟨_, hxF⟩, isPreconnected_connectedComponentIn⟩)
    obtain ⟨g, hg, hH, sign, hs, hEq⟩ := actual_core_funnel_model Γ C hInv hc hconv hgeo hB o ho x hxC
    exact actual_funnel_component_area_le_original_frontier Γ (F ⟨_, hqU⟩) x hxF
      g hg hH sign hs hEq Ω hΩ hFinite hLocal
  have hUnion : (⋃ A : family, A.val) = U := by
    ext q
    constructor
    · intro hq
      obtain ⟨A, hA⟩ := mem_iUnion.mp hq
      exact hSub A hA
    · intro hq
      exact mem_iUnion.mpr
        ⟨⟨F ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩⟩, mem_connectedComponentIn hq⟩
  have hDisA : Pairwise (fun A B : family => Disjoint (Ω ∩ A.val) (Ω ∩ B.val)) :=
    pairwise_disjoint_mono hDis (fun _ => inter_subset_right)
  have hDisB : Pairwise (fun A B : family => Disjoint (frontier Ω ∩ A.val) (frontier Ω ∩ B.val)) :=
    pairwise_disjoint_mono hDis (fun _ => inter_subset_right)
  have hA : Ω \ imageDomain Γ C = ⋃ A : family, Ω ∩ A.val := by
    rw [← inter_iUnion, hUnion]
    rfl
  calc
    OrbitSurface.area Γ (Ω \ imageDomain Γ C) =
        ∑' A : family, OrbitSurface.area Γ (Ω ∩ A.val) := by
      rw [hA, measure_iUnion hDisA (fun A => hΩ.inter (hOpen A).measurableSet)]
    _ ≤ ∑' A : family,
        (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω ∩ A.val) :=
      ENNReal.tsum_le_tsum hBound
    _ = (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω ∩ U) := by
      rw [← measure_iUnion hDisB (fun A => isClosed_frontier.measurableSet.inter (hOpen A).measurableSet),
        ← inter_iUnion, hUnion]
    _ ≤ _ := measure_mono inter_subset_left


open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1

/-- Apply the exterior estimate to the paper's actual finite-generated
non-elementary core on its coherent cover. The only input identifying
the core boundary is the independently registered finite-type geometry. -/
theorem actual_axes_hull_exterior_area_le_original_frontier
    (G : Subgroup PSL2) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (l : SL2Lift G) (hFG : G.FG) (hNonElem : ¬IsCyclic G)
    (Ω : Set (OrbitSurface l.group)) (hΩ : MeasurableSet Ω)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFinite :
      let : DiscreteTopology l.group := CoherentLift.lift_discrete G l
      let : IsCancelSMul l.group ℍ := CoherentLift.lift_free G l
      OrbitSurface.area l.group Ω ≠ ⊤) :
    let : DiscreteTopology l.group := CoherentLift.lift_discrete G l
    let : IsCancelSMul l.group ℍ := CoherentLift.lift_free G l
    OrbitSurface.area l.group (Ω \ imageDomain l.group (CoreCover.coreDomain G)) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group)) (frontier Ω) := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete G l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free G l
  let C := CoreCover.coreDomain G
  have hI : Invariant l.group C := WP.V5.Stage1.FGCore.core_invariant G l
  have hc : IsClosed C := CoreCover.coreDomain_closed G
  have hconv : GeodesicallyConvex C := CoreCover.coreDomain_convex G
  obtain ⟨⟨o, ho⟩, hgeo, _, hFront⟩ :=
    WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry G l hFG hNonElem
  have hNativeFront : OrbitSurface.projection l.group '' frontier C =
      frontier (imageDomain l.group C) := by
    rw [← preimage_frontier l.group C hI,
      Set.image_preimage_eq _ (OrbitSurface.projection_surjective l.group)]
  rw [hNativeFront] at hFront
  let : CompactSpace (frontier (imageDomain l.group C)) :=
    isCompact_iff_compactSpace.mp hFront
  let e := boundaryAmbientHomeomorph l.group C hI hc
  have hB : IsCompact (boundary l.group C) := by
    apply isCompact_iff_compactSpace.mpr
    exact ⟨by
      rw [← Set.range_eq_univ.mpr e.symm.surjective, ← Set.image_univ]
      exact isCompact_univ.image e.symm.continuous⟩
  exact actual_core_exterior_area_le_original_frontier l.group C hI hc hconv hgeo
    hB o ho Ω hΩ hFinite hLocal

end WP.V5.Local.ConformalWitness.AnchoredHull
