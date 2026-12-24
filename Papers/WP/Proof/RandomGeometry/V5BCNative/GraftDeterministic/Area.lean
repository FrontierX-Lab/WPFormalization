import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Projection
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.TriangleInteriorArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarAddressCompletion.Address

/-! The original triangle area pushes forward to the native quotient area
restricted to the union of the actual open triangle images. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CanonicalGraftAtlas OpeningHead StarAddressCompletion
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.NativeQuotient

def graftOrbitTile (g : GraftedData) (v : GraftVertex g) :
    Set (OrbitSurface (canonicalGraftGroup g)) :=
  projection (canonicalGraftGroup g) '' graftTriangleInterior g v

theorem isOpen_graftOrbitTile (g : GraftedData) (v : GraftVertex g) :
    IsOpen (graftOrbitTile g v) :=
  (isOpenQuotientMap_projection (canonicalGraftGroup g)).isOpenMap _
    (isOpen_graftTriangleInterior g v)

private theorem projection_eq_on_tiles (g : GraftedData) {v w : GraftVertex g}
    {x y : ℍ} (hx : x ∈ graftTriangleInterior g v) (hy : y ∈ graftTriangleInterior g w)
    (h : projection (canonicalGraftGroup g) x = projection (canonicalGraftGroup g) y) :
    v = w ∧ x = y := by
  let Γ := canonicalGraftGroup g
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ x y).mp h
  change (a : PSL2) • x = y at ha
  have hOne : (a : PSL2) = 1 := by
    by_contra hn
    obtain ⟨u,s,hs⟩ := graftHolonomy_smul_tile_mem_exterior g (a : PSL2) a.property hn v hx
    rw [ha] at hs
    exact disjoint_left.mp (graftFoldExterior_avoids_triangle g u w s) hs hy
  rw [hOne,one_smul] at ha
  refine ⟨?_,ha⟩
  by_contra hn
  exact disjoint_left.mp (pairwise_graftTriangleInterior g hn) hx (ha.symm ▸ hy)

theorem pairwise_graftOrbitTile (g : GraftedData) :
    Pairwise (fun v w => Disjoint (graftOrbitTile g v) (graftOrbitTile g w)) := by
  intro v w h
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact h (projection_eq_on_tiles g hx hy he.symm).1

theorem graftOrbitProjection_injOn_triangle (g : GraftedData) (v : GraftVertex g) :
    InjOn (projection (canonicalGraftGroup g)) (graftTriangleInterior g v) :=
  fun _ hx _ hy h => (projection_eq_on_tiles g hx hy h).2

private theorem triangle_chart_map_area (g : GraftedData) (v : GraftVertex g) :
    triangleArea.map (fun z : Triangle => (canonicalGraftAtlas g).chart v • z.val) =
      volume.restrict (graftTriangleInterior g v) := by
  let A := (canonicalGraftAtlas g).chart v
  let F : ℍ → ℍ := fun z => A • z
  let hF := WP.V5.RootedHolonomy.measurePreserving_psl A
  change triangleArea.map (F ∘ (Subtype.val : Triangle → ℍ)) = _
  rw [←Measure.map_map hF.measurable measurable_subtype_coe,triangleArea_coe_map_interior]
  have hU : F ⁻¹' graftTriangleInterior g v = developedTriangleInterior := by
    ext z
    change A • z ∈ (fun x : ℍ => A • x) '' developedTriangleInterior ↔ _
    constructor
    · rintro ⟨y,hy,he⟩
      exact MulAction.injective A he ▸ hy
    · exact fun hz => ⟨z,hz,rfl⟩
  have h := Measure.restrict_map hF.measurable (isOpen_graftTriangleInterior g v).measurableSet
    (μ := (volume : Measure ℍ))
  change ((volume : Measure ℍ).map F).restrict _ = _ at h
  rw [hF.map_eq,hU] at h
  exact h.symm

private theorem graftMeasure_piece (g : GraftedData) (v : GraftVertex g)
    (E : Set (OrbitSurface (canonicalGraftGroup g))) (hE : MeasurableSet E) :
    (triangleArea.map (fun z : Triangle => projection (canonicalGraftGroup g)
        ((canonicalGraftAtlas g).chart v • z.val))) E =
      area (canonicalGraftGroup g) (E ∩ graftOrbitTile g v) := by
  let Γ := canonicalGraftGroup g
  let Q := projection Γ
  let U := graftTriangleInterior g v
  let F : Triangle → ℍ := fun z => (canonicalGraftAtlas g).chart v • z.val
  have hFm : Measurable F := (continuous_const_smul _).measurable.comp measurable_subtype_coe
  change (triangleArea.map (Q ∘ F)) E = area Γ (E ∩ Q '' U)
  rw [←Measure.map_map (measurable_projection Γ) hFm,triangle_chart_map_area,
    Measure.map_apply (measurable_projection Γ) hE,
    Measure.restrict_apply (measurable_projection Γ hE)]
  have hs : MeasurableSet (Q ⁻¹' E ∩ U) :=
    (measurable_projection Γ hE).inter (isOpen_graftTriangleInterior g v).measurableSet
  have hInj : InjOn Q (Q ⁻¹' E ∩ U) :=
    (graftOrbitProjection_injOn_triangle g v).mono inter_subset_right
  rw [←native_area_image Γ hs hInj,Set.image_preimage_inter]

theorem continuous_graftOrbitMap (g : GraftedData) (G : GraftMetricRegularity g) :
    Continuous (graftOrbitMap g G) := by
  let : MetricSpace (OrbitSurface (canonicalGraftGroup g)) :=
    metricSpaceFromSpecification _ (quotientGeometrySpecification _)
  have hc := (graftOrbitMap_lipschitz g G).continuous
  rwa [WP.V5.Local.Statements.quotient_native_topology] at hc

/-- The open triangle orbit images carry exactly all the original graft area. -/
theorem graftOrbitMap_area_restrict (g : GraftedData) (G : GraftMetricRegularity g) :
    (graftedArea g G).map (graftOrbitMap g G) =
      (area (canonicalGraftGroup g)).restrict (⋃ v : GraftVertex g, graftOrbitTile g v) := by
  classical
  let : Countable (GraftVertex g) := (vertexAddress_injective g).countable
  have hF := (continuous_graftOrbitMap g G).measurable
  ext E hE
  rw [graftedArea,Measure.map_sum hF.aemeasurable,Measure.sum_apply _ hE,
    Measure.restrict_apply hE,Set.inter_iUnion,measure_iUnion]
  · apply tsum_congr
    intro v
    rw [Measure.map_map hF (piece_lipschitz g G v).continuous.measurable]
    simp only [Function.comp_def,graftOrbitMap_piece]
    exact graftMeasure_piece g v E hE
  · intro v w h
    exact (pairwise_graftOrbitTile g h).mono inter_subset_right inter_subset_right
  · intro v
    exact hE.inter (isOpen_graftOrbitTile g v).measurableSet

/-- The actual unnormalized graft area is locally finite for its original
chain metric. No label escape or metric completeness is needed here. -/
theorem graftedArea_locallyFinite (g : GraftedData) (G : GraftMetricRegularity g) :
    IsLocallyFiniteMeasure (graftedArea g G) := by
  let Γ := canonicalGraftGroup g
  let : IsLocallyFiniteMeasure (area Γ) := native_area_locallyFinite Γ
  have hF := continuous_graftOrbitMap g G
  constructor
  intro x
  obtain ⟨W,hx,hOpen,hFin⟩ := (area Γ).exists_isOpen_measure_lt_top (graftOrbitMap g G x)
  refine ⟨(graftOrbitMap g G) ⁻¹' W,(hOpen.preimage hF).mem_nhds hx,?_⟩
  rw [←Measure.map_apply hF.measurable hOpen.measurableSet,graftOrbitMap_area_restrict,
    Measure.restrict_apply hOpen.measurableSet]
  exact (measure_mono inter_subset_left).trans_lt hFin

end WP.V5.Brownian.BC.GraftDeterministic
