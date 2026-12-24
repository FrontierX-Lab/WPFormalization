import Papers.WP.Proof.Geometry.SourceBorderedClassics.SourceBorderedArea
import Papers.WP.Proof.Geometry.SourceBorderedClassics.SourceBorderedLoopStraightening
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts
import Papers.WP.Proof.Geometry.OriginalGeodesicEndUniqueness
import Papers.WP.Proof.External.ShortBorderedPeripheralGeometry

/-! Original bordered cusp exclusion and compact-annulus class identification,
through the very same intrinsic source, ambient deck and physical measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Stage1.BorderedClassics
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.External.ShortBorderedPeripheralGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CollarInjectivity WP.V5.Stage1.OriginalGeodesics WP.V5.Stage1.CyclicFaces
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.Axial

variable (B : BorderedGeometry.{u,v}) (l : SL2Lift (sourceDeck B.surface))

local instance sourcePeripheralDeckDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance sourcePeripheralDeckFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

local notation "S" => B.surface
local notation "axisFor" => axisToSL S l
local notation "full" => sourceOrbitLoop S l
local notation "inclusion" => sourceOrbitMap S l

private theorem sourceOrbitLoop_circleMap (f : ClosedLoop B.surface.Point) (z : LoopCircle) :
    (full f).circleMap z = inclusion (f.circleMap z) := by
  induction z using Quot.ind
  rfl

/-- The original cusp embedding gives the actual closed end in the full orbit.
The open inner image is proved by actual two-dimensional invariance of domain;
no boundaryless chart is ascribed to the original B. -/
private def fullCuspEnd (f : ClosedLoop B.surface.Point) (E : CuspEndBoundedBy f) :
    CuspEndBoundedBy (full f) := by
  let F := (sourceOrbitMap S l).comp E.map
  have hClosed : IsClosedEmbedding F :=
    (sourceOrbit_closedEmbedding S l).comp E.closedEmbedding
  have hOpen : IsOpen (F '' {p | 0 < p.2.val}) := by
    let J := Ioi (0 : ℝ)
    let : Nonempty J := ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩⟩
    let : ChartedSpace ℝ LoopCircle := loopCircleCharts
    let : ChartedSpace ℝ J := isOpen_Ioi.isOpenEmbedding_subtypeVal.singletonChartedSpace
    let : ChartedSpace (ℝ × ℝ) (LoopCircle × J) := prodChartedSpace ℝ LoopCircle ℝ J
    let : ChartedSpace (ℝ × ℝ) (OrbitSurface l.group) := orbitCharts l.group
    let j (p : LoopCircle × J) : LoopCircle × Ici (0 : ℝ) :=
      (p.1, ⟨p.2.val, mem_Ici.mpr (le_of_lt (mem_Ioi.mp p.2.property))⟩)
    have hj : Continuous j := by fun_prop
    have hji : Function.Injective j := by
      intro p q h
      exact Prod.ext (congrArg (fun r : LoopCircle × Ici (0 : ℝ) => r.1) h)
        (Subtype.ext (congrArg (fun r : LoopCircle × Ici (0 : ℝ) => r.2.val) h))
    have hImg : range (F ∘ j) = F '' {p | 0 < p.2.val} := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨j z, z.2.property, rfl⟩
      · rintro ⟨⟨z, t⟩, ht, rfl⟩
        exact ⟨(z, ⟨t.val, ht⟩), rfl⟩
    rw [← hImg]
    exact (charted_isOpenMap (F ∘ j) (F.continuous.comp hj)
      (hClosed.isEmbedding.injective.comp hji)).isOpen_range
  have hBoundary (z : LoopCircle) : F (z, ⟨0, by simp⟩) = (full f).circleMap z := by
    simp only [F, ContinuousMap.comp_apply, E.boundary, sourceOrbitLoop_circleMap]
  refine ⟨F, hClosed, hBoundary, hOpen, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨⟨z, t⟩, rfl⟩ := hClosed.isClosed_range.frontier_subset hx
    have ht : t = ⟨0, by simp⟩ := by
      apply Subtype.ext
      by_contra hne
      have hin : F (z, t) ∈ interior (range F) := interior_maximal
        (image_subset_range _ _) hOpen ⟨(z, t), lt_of_le_of_ne t.property (Ne.symm hne), rfl⟩
      exact (show F (z, t) ∉ interior (range F) from hx.2) hin
    rw [ht, hBoundary]
    induction z using Quot.ind with
    | _ t => exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    rw [hClosed.isClosed_range.frontier_eq]
    refine ⟨⟨(Quot.mk loopCircleEndpoint t, ⟨0, by simp⟩), hBoundary _⟩, ?_⟩
    intro hInt
    let V := inclusion ⁻¹' interior (range F)
    have hV : IsOpen V := isOpen_interior.preimage (sourceOrbitMap S l).continuous
    have hSub : V ⊆ range E.map := by
      intro y hy
      obtain ⟨z, hz⟩ := interior_subset hy
      exact ⟨z, (sourceOrbit_isometry S l).injective hz⟩
    have hMem : f.map t ∈ interior (range E.map) := interior_maximal hSub hV hInt
    have hOld : f.map t ∈ frontier (range E.map) := E.frontier_eq.symm ▸ mem_range_self (f := f.map) t
    exact hOld.2 hMem

include l in
theorem source_cusp_no_axial (R : BoundaryRealization B)
    (h : (intrinsicInterior B).Nonempty)
    (f : ClosedLoop B.surface.Point) (E : CuspEndBoundedBy f) (γ : B.curves.Primitive) :
    ¬ B.curves.trace γ ⊆ range E.map := by
  intro hT
  let a := axisFor (B.curves.representative γ)
  let F := fullCuspEnd B l f E
  have hSub : range F.map ⊆ imageDomain l.group B.surface.domain := by
    rw [← sourceOrbit_range S l]
    rintro _ ⟨p, rfl⟩
    exact ⟨E.map p, rfl⟩
  have hFin : OrbitSurface.area l.group (range F.map) ≠ ⊤ := ne_of_lt
    ((measure_mono hSub).trans_lt (lt_top_iff_ne_top.mpr (source_ambient_area_finite B l R h)))
  have hTrace : OrbitSurface.projection l.group '' range a.axis ⊆ range F.map := by
    rw [← sourceOrbit_imageTrace B l γ]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := hT hp
    exact ⟨q, rfl⟩
  exact no_periodic_geodesic_in_cusp l.group (full f) F hFin a.axis a.isometry a.period
    a.period_pos (primitiveAxis_period_isLeast l.group a).1.2 hTrace

include l in
theorem source_annulus_axial_class (f g : ClosedLoop B.surface.Point) (E : AnnulusBetween f g)
    (γ : B.curves.Primitive) (hf : f.Simple) (hp : f.PositiveHomotopyLength)
    (hTrace : B.curves.trace γ ⊆ range E.map) :
    (primitiveLoop B γ).UnorientedFreelyHomotopic f := by
  let A := (sourceOrbitMap S l).comp E.map
  let U := range A
  let a := axisFor (B.curves.representative γ)
  let x := a.axis 0
  let b := (deckEquiv l.group).symm a.deck
  have hU (t : ℝ) : OrbitSurface.projection l.group (a.axis t) ∈ U := by
    have hz : OrbitSurface.projection l.group (a.axis t) ∈ sourceOrbit S l '' B.curves.trace γ :=
      (sourceOrbit_imageTrace B l γ).symm ▸ ⟨_, mem_range_self t, rfl⟩
    obtain ⟨q, hq, he⟩ := hz
    obtain ⟨s, rfl⟩ := hTrace hq
    exact ⟨s, he⟩
  have hA : IsEmbedding A := (A.continuous.isClosedEmbedding
    ((sourceOrbit_isometry S l).injective.comp E.injective)).isEmbedding
  let e : (LoopCircle × unitInterval) ≃ₜ U := hA.toHomeomorph
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : PathConnectedSpace LoopCircle :=
    (show Function.Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace
      continuous_quot_mk
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : PathConnectedSpace U := e.pathConnectedSpace
  let : LocallyPathConnectedSpace U := e.locallyPathConnectedSpace
  let K (z : ℍ) := MulAction.stabilizer l.group
    (connectedComponentIn (OrbitSurface.projection l.group ⁻¹' U) z)
  have hb : b ∈ K x := primitive_axis_deck_mem_connected_stabilizer l.group U a hU
  obtain ⟨k, hk⟩ := connected_stabilizer_eq_zpowers_of_cylinder l.group U e x (hU 0)
  let : IsCyclic (K x) := (Subgroup.isCyclic_iff_exists_zpowers_eq_top (K x)).mpr ⟨k, hk.symm⟩
  have hK : K x = Subgroup.zpowers b :=
    (cyclic_subgroup_containing_axis_eq_zpowers l.group (K x) a hb).1
  obtain ⟨F, d, hFC, hF, hEnd⟩ := exists_source_deck_lift S l f
  have hd := source_deck_hyperbolic_of_positive S l f hp F hFC hF d hEnd
  have hPrim := FreeLoops.primitive_of_simple_hyperbolic_lift l.group (full f)
    ((sourceOrbitLoop_simple_iff S l f).mpr hf) F (congrFun hF) d hEnd hd
  have hFmem (t : unitInterval) : OrbitSurface.projection l.group (F t) ∈ U := by
    change (OrbitSurface.projection l.group ∘ F) t ∈ _
    rw [congrFun hF t]
    exact ⟨(Quot.mk loopCircleEndpoint t, 0), congrArg inclusion (E.boundary_zero _)⟩
  have hdK : d ∈ K (F 0) := by
    change d ∈ MulAction.stabilizer l.group
      (connectedComponentIn (OrbitSurface.projection l.group ⁻¹' U) (F 0))
    rw [← subregionDeckGroup_eq_connected_stabilizer l.group U (F 0) (hFmem 0)]
    let G : Path (F 0) (d • F 0) := {
      toFun := F
      continuous_toFun := F.continuous
      source' := rfl
      target' := hEnd }
    exact (mem_subregionDeckGroup_iff_joinedIn l.group U (F 0) (hFmem 0) d).mpr
      ⟨G, hFmem⟩
  obtain ⟨c, _, hConj⟩ := subregion_stabilizer_deck_conjugacy l.group U x (F 0) (hU 0) (hFmem 0)
  change K (F 0) = (K x).map (MulAut.conj c).toMonoidHom at hConj
  rw [hK, MonoidHom.map_zpowers] at hConj
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hConj ▸ hdK)
  change ((MulAut.conj c) b) ^ n = d at hn
  have hd0 : d ≠ 1 := fun hd1 => Classification.hyperbolic_smul_ne d hd UpperHalfPlane.I (by simp [hd1])
  let a' := PrimitiveAxisBridge.primitiveAxis l.group d hd hPrim
  have hClass : Classes.classOf l.group a = Classes.classOf l.group a' := by
    apply (Classes.class_eq_iff l.group _ _).mpr
    refine ⟨deckEquiv l.group c, ?_⟩
    rcases WP.Geometry.HyperbolicCusps.primitive_zpow_exponent
      ((MulAut.conj c) b) d hd0 hPrim n hn.symm with he | he
    · left
      rw [he, zpow_one] at hn
      change deckEquiv l.group d = _
      rw [← hn]
      simp only [MulAut.conj_apply, map_mul, map_inv, b, MulEquiv.apply_symm_apply]
    · right
      rw [he, zpow_neg_one] at hn
      change deckEquiv l.group d = _
      rw [← hn]
      simp only [MulAut.conj_apply, map_mul, map_inv, b, MulEquiv.apply_symm_apply]
      group
  apply source_unoriented_of_full S l
  rw [sourceOrbit_primitiveLoop B l]
  have h1 := (FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mpr hClass
  obtain ⟨H⟩ := FreeLoops.freelyHomotopic_primitiveLoop_of_lift l.group (full f) F hF d hEnd hd hPrim
  exact FreeLoops.unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ h1 ⟨H.symm⟩

include l in
theorem source_borderedPeripheralClassics (R : BoundaryRealization B)
    (h : (intrinsicInterior B).Nonempty) : BorderedPeripheralClassics B R where
  cusp_no_axial := source_cusp_no_axial B l R h
  annulus_axial_class := source_annulus_axial_class B l

end WP.V5.Stage1.BorderedClassics
