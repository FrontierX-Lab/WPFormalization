import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.ActualAtlas
import Papers.WP.Proof.Topology.StandardOrientableModel

/-! An actual topological atlas for a collared regular neighborhood with
any finite number of boundary cycles. It retains the original subtype,
not a separately declared surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped Manifold

namespace WP.V5.Local.ConformalWitness.CollaredRegionAtlas
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1
open WP.V5.Local.ConformalWitness.OneBoundaryAtlas

variable {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)

/-- Native circle of each actual boundary cycle of the same finite spine. -/
private def cycleCircle (c : D.rotation.BoundaryCycle N) :
    AddCircle (1:ℝ) ≃ₜ BoundaryCycleSpace N D.rotation c :=
  loopCircleHomeomorphAddCircle.symm.trans (canonicalCycleCircleHomeomorph N D.rotation c)

def cycleCollarMap (hC : StrongTrace.SpineCollars D) (c : D.rotation.BoundaryCycle N) :
    AddCircle (1:ℝ) × Ici (0:ℝ) → D.region :=
  fun q => (hC.choose ((cycleCircle N D c q.1).val,q.2)).val

private theorem cycleCollarMap_isOpenEmbedding (hC : StrongTrace.SpineCollars D) (c : D.rotation.BoundaryCycle N) :
    IsOpenEmbedding (cycleCollarMap N D hC c) := by
  have ho : IsOpen {w : BoundaryWalkSpace N D.rotation | boundaryWalkCycle N D.rotation w=c} := by
    change IsOpen ((boundaryWalkCycle N D.rotation) ⁻¹' {c})
    exact (isOpen_discrete _).preimage (boundaryWalkCycle N D.rotation).continuous
  have hEmbed : IsOpenEmbedding (fun q => (cycleCircle N D c q).val) :=
    ho.isOpenEmbedding_subtypeVal.comp (cycleCircle N D c).isOpenEmbedding
  exact (complement_inclusion_isOpenEmbedding N D).comp
    (hC.choose.isOpenEmbedding.comp (hEmbed.prodMap IsOpenEmbedding.id))

private theorem fullCollar_frontier_iff (hC : StrongTrace.SpineCollars D)
    (w : BoundaryWalkSpace N D.rotation × Ici (0:ℝ)) :
    (hC.choose w).val.val ∈ frontier D.region ↔ w.2.val=0 := by
  constructor
  · intro hw
    obtain ⟨q,hq⟩ := D.boundaryHomeo.surjective ⟨(hC.choose w).val,hw⟩
    have he : hC.choose (q,⟨0,by simp⟩) = hC.choose w := by
      apply Subtype.ext
      exact (hC.choose_spec q).trans (congrArg Subtype.val hq)
    exact (congrArg (fun p : BoundaryWalkSpace N D.rotation × Ici (0:ℝ) => p.2.val)
      (hC.choose.injective he)).symm
  · intro hw
    have he : w = (w.1,⟨0,by simp⟩) := Prod.ext rfl (Subtype.ext hw)
    rw [he,congrArg Subtype.val (hC.choose_spec w.1)]
    exact (D.boundaryHomeo w.1).property

private def cycleHalfChart (hC : StrongTrace.SpineCollars D) (c : D.rotation.BoundaryCycle N) (a : ℝ) :
    OpenPartialHomeomorph D.region (EuclideanHalfSpace 2) :=
  (cylinderHalfChart a).lift_openEmbedding (cycleCollarMap_isOpenEmbedding N D hC c)

private theorem cycleHalfChart_cover (hC : StrongTrace.SpineCollars D)
    (p : D.region) (hp : p.val ∉ N.support) :
    ∃ (c : D.rotation.BoundaryCycle N) (a : ℝ), p ∈ (cycleHalfChart N D hC c a).source := by
  obtain ⟨w,hw⟩ := hC.choose.surjective ⟨p,hp⟩
  let c := boundaryWalkCycle N D.rotation w.1
  let q := ((cycleCircle N D c).symm ⟨w.1,rfl⟩,w.2)
  obtain ⟨a,ha⟩ := cylinderHalfChart_cover q
  refine ⟨c,a,q,ha,?_⟩
  change (hC.choose (((cycleCircle N D c) ((cycleCircle N D c).symm ⟨w.1,rfl⟩)).val,w.2)).val=p
  rw [Homeomorph.apply_symm_apply]
  exact congrArg Subtype.val hw

private theorem cycleHalfChart_normal_iff (hC : StrongTrace.SpineCollars D)
    (c : D.rotation.BoundaryCycle N) (a : ℝ) (p : D.region) (hp : p ∈ (cycleHalfChart N D hC c a).source) :
    (cycleHalfChart N D hC c a p).val 0 = 0 ↔ p.val ∈ frontier D.region := by
  obtain ⟨q,_,rfl⟩ := hp
  rw [cycleHalfChart,OpenPartialHomeomorph.lift_openEmbedding_apply,cylinderHalfChart_normal]
  exact (fullCollar_frontier_iff N D hC ((cycleCircle N D c q.1).val,q.2)).symm

/-- The actual topological connected components of the frontier are
exactly the finite existing boundary cycles. -/
def frontierComponentsEquiv :
    ConnectedComponents {p : D.region | p.val ∈ frontier D.region} ≃ D.rotation.BoundaryCycle N := by
  classical
  let W := BoundaryWalkSpace N D.rotation
  let cycle := boundaryWalkCycle N D.rotation
  let base (c : D.rotation.BoundaryCycle N) : W := (cycleCircle N D c 0).val
  have hBase (c : D.rotation.BoundaryCycle N) : cycle (base c) = c := (cycleCircle N D c 0).property
  let f (c : D.rotation.BoundaryCycle N) := ConnectedComponents.mk (base c)
  have hInj : Function.Injective f := by
    intro c d he
    have h := congrArg cycle.continuous.connectedComponentsMap he
    simp only [f,Continuous.connectedComponentsMap_mk,hBase] at h
    have he' : connectedComponent c = connectedComponent d := Quotient.exact h
    rw [connectedComponent_eq_singleton,connectedComponent_eq_singleton] at he'
    exact Set.singleton_injective he'
  have hSurj : Function.Surjective f := by
    intro q
    obtain ⟨w,rfl⟩ := ConnectedComponents.surjective_coe q
    let c := cycle w
    let g (x : AddCircle (1:ℝ)) : W := (cycleCircle N D c x).val
    have hg : Continuous g := continuous_subtype_val.comp (cycleCircle N D c).continuous
    have hw : w ∈ range g := by
      obtain ⟨y,hy⟩ := (cycleCircle N D c).surjective ⟨w,rfl⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    have hPre : IsPreconnected (range g) := isPreconnected_range hg
    have hb : base c∈connectedComponent w := hPre.subset_connectedComponent hw (mem_range_self 0)
    exact ⟨c,Quotient.sound (connectedComponent_eq_iff_mem.mpr hb)⟩
  exact (WP.Topology.StandardOrientable.componentsEquiv D.boundaryHomeo).symm.trans
    (Equiv.ofBijective f ⟨hInj,hSurj⟩).symm

variable [ChartedSpace ℂ X] (hC : StrongTrace.SpineCollars D)

private def regionAtlas : Set (OpenPartialHomeomorph D.region (EuclideanHalfSpace 2)) :=
  {e | (∃ (p : D.region) (hp : p.val ∈ interior D.region),
      e = regionInteriorHalfChart D.region p hp) ∨
    ∃ (c : D.rotation.BoundaryCycle N) (a : ℝ), e = cycleHalfChart N D hC c a}

private theorem charts_cover (p : D.region) : ∃ e∈regionAtlas N D hC, p∈e.source := by
  classical
  by_cases hp : p.val∈interior D.region
  · exact ⟨_,Or.inl ⟨p,hp,rfl⟩,regionInteriorHalfChart_mem_source D.region p hp⟩
  · obtain ⟨c,a,ha⟩ := cycleHalfChart_cover N D hC p (fun h => hp (D.support_interior h))
    exact ⟨_,Or.inr ⟨c,a,rfl⟩,ha⟩

/-- Concrete collared atlas on the original neighborhood subtype. -/
@[instance_reducible]
def actualRegionChartedSpace : ChartedSpace (EuclideanHalfSpace 2) D.region where
  atlas := regionAtlas N D hC
  chartAt p := (charts_cover N D hC p).choose
  mem_chart_source p := (charts_cover N D hC p).choose_spec.2
  chart_mem_atlas p := (charts_cover N D hC p).choose_spec.1

/-- The atlas makes the original region a topological manifold with physical
frontier exactly equal to its manifold boundary. -/
theorem actualRegion_manifold_boundary :
    letI := actualRegionChartedSpace N D hC
    IsManifold (𝓡∂ 2) 0 D.region ∧
      ModelWithCorners.boundary (I := 𝓡∂ 2) D.region = Subtype.val ⁻¹' frontier D.region := by
  let := actualRegionChartedSpace N D hC
  refine ⟨inferInstance,?_⟩
  have hNormal (e : OpenPartialHomeomorph D.region (EuclideanHalfSpace 2))
      (he : e ∈ regionAtlas N D hC) (p : D.region) (hp : p∈e.source) :
      (e p).val 0=0 ↔ p.val∈frontier D.region := by
    rcases he with ⟨q,hq,rfl⟩ | ⟨c,a,rfl⟩
    · exact iff_of_false (ne_of_gt (regionInteriorHalfChart_normal_pos D.region q hq p hp))
        (fun h => h.2 (regionInteriorHalfChart_source_interior D.region q hq p hp))
    · exact cycleHalfChart_normal_iff N D hC c a p hp
  ext p
  have h := hNormal (chartAt (EuclideanHalfSpace 2) p)
    (chart_mem_atlas (EuclideanHalfSpace 2) p) p (mem_chart_source (EuclideanHalfSpace 2) p)
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using h

end WP.V5.Local.ConformalWitness.CollaredRegionAtlas
