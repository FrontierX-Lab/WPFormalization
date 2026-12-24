import Papers.WP.Proof.Geometry.ActualCollarHalfPlaneCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- A boundaryless plane chart takes values strictly inside the true half-plane. -/
def complexHalfPlaneInterior : ℂ → EuclideanHalfSpace 2 :=
  fun z => normalFirstHalfPlane (z.im, ⟨Real.exp z.re, (Real.exp_pos _).le⟩)

theorem complexHalfPlaneInterior_isOpenEmbedding : IsOpenEmbedding complexHalfPlaneInterior := by
  let f : ℝ → Ici (0 : ℝ) := fun x => ⟨Real.exp x, (Real.exp_pos _).le⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_isEmbedding_isOpenMap
      (IsEmbedding.of_comp (Real.continuous_exp.subtype_mk _) continuous_subtype_val
        Real.isOpenEmbedding_exp.isEmbedding)
      (Real.isOpenEmbedding_exp.isOpenMap.codRestrict _)
  exact normalFirstHalfPlane.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap hf).comp
      ((Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)).isOpenEmbedding))

@[simp] theorem complexHalfPlaneInterior_normal (z : ℂ) :
    (complexHalfPlaneInterior z).val 0 = Real.exp z.re := rfl

/-- The original ambient interior, included in the SAME subtype core. -/
def actualCoreInteriorInclusion (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) :
    interior (deepParabolicTruncation Γ δ) → deepParabolicTruncation Γ δ :=
  fun p => ⟨p.val, interior_subset p.property⟩

theorem actualCoreInteriorInclusion_isOpenEmbedding (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) :
    IsOpenEmbedding (actualCoreInteriorInclusion Γ δ) := by
  have he : IsEmbedding (actualCoreInteriorInclusion Γ δ) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : range (actualCoreInteriorInclusion Γ δ) =
      Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hp
      exact ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩
  rw [hr]
  exact isOpen_interior.preimage continuous_subtype_val

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (δ : ℝ)

/-- Original quotient-chart restriction on the true ambient interior; no replacement
of the existing quotient atlas or of the core's subspace topology. -/
def actualCoreInteriorHalfPlaneChart (p : deepParabolicTruncation Γ δ)
    (hp : p.val ∈ interior (deepParabolicTruncation Γ δ)) :
    OpenPartialHomeomorph (deepParabolicTruncation Γ δ) (EuclideanHalfSpace 2) := by
  let U : TopologicalSpace.Opens (OrbitSurface Γ) :=
    ⟨interior (deepParabolicTruncation Γ δ), isOpen_interior⟩
  let hU : Nonempty U := ⟨⟨p.val, hp⟩⟩
  let e : OpenPartialHomeomorph U (EuclideanHalfSpace 2) :=
    ((chartAt ℂ p.val).subtypeRestr hU).trans
      (complexHalfPlaneInterior_isOpenEmbedding.toOpenPartialHomeomorph complexHalfPlaneInterior)
  exact e.lift_openEmbedding (actualCoreInteriorInclusion_isOpenEmbedding Γ δ)

theorem actualCoreInteriorHalfPlaneChart_mem_source (p : deepParabolicTruncation Γ δ)
    (hp : p.val ∈ interior (deepParabolicTruncation Γ δ)) :
    p ∈ (actualCoreInteriorHalfPlaneChart Γ δ p hp).source := by
  refine ⟨⟨p.val, hp⟩, ?_, Subtype.ext rfl⟩
  exact ⟨⟨mem_univ _, mem_chart_source ℂ p.val⟩, mem_univ _⟩

theorem actualCoreInteriorHalfPlaneChart_source_interior (p r : deepParabolicTruncation Γ δ)
    (hp : p.val ∈ interior (deepParabolicTruncation Γ δ))
    (hr : r ∈ (actualCoreInteriorHalfPlaneChart Γ δ p hp).source) :
    r.val ∈ interior (deepParabolicTruncation Γ δ) := by
  obtain ⟨x, _hx, rfl⟩ := hr
  exact x.property

theorem actualCoreInteriorHalfPlaneChart_normal_pos (p r : deepParabolicTruncation Γ δ)
    (hp : p.val ∈ interior (deepParabolicTruncation Γ δ))
    (hr : r ∈ (actualCoreInteriorHalfPlaneChart Γ δ p hp).source) :
    0 < (actualCoreInteriorHalfPlaneChart Γ δ p hp r).val 0 := by
  obtain ⟨x, _hx, rfl⟩ := hr
  rw [actualCoreInteriorHalfPlaneChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact Real.exp_pos _

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : ActualIdealIndex Γ o F hD → Γ)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

/-- The atlas contains only the proved original interior restrictions and same-joint
actual cusp charts, not arbitrary charts with an asserted boundary label. -/
def actualCoreNativeHalfPlaneAtlas :
    Set (OpenPartialHomeomorph (deepParabolicTruncation Γ δ) (EuclideanHalfSpace 2)) :=
  {e | (∃ (p : deepParabolicTruncation Γ δ)
      (hp : p.val ∈ interior (deepParabolicTruncation Γ δ)),
        e = actualCoreInteriorHalfPlaneChart Γ δ p hp) ∨
    ∃ (c : ParabolicCuspClass Γ) (a : ℝ),
      let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall.le hcut c
      e = actualCoreCollarHalfPlaneChart Γ (γ i) (hprim i) (P i) (q i) (hform i) (hq i)
        δ hδ hsmall a}

theorem actualCoreNativeHalfPlaneChart_exists (p : deepParabolicTruncation Γ δ) :
    ∃ e ∈ actualCoreNativeHalfPlaneAtlas Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut, p ∈ e.source := by
  classical
  by_cases hp : p.val ∈ frontier (deepParabolicTruncation Γ δ)
  · obtain ⟨c, hc⟩ := mem_iUnion.mp
      ((actualCoreFrontier_eq_cuspClass_frontiers Γ hf δ hδ hsmall).subset hp)
    let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall.le hcut c
    have hown : p.val ∈ frontier (cuspRegion Γ δ (γ i)) := by
      rw [actualJointCuspRegion_eq Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c δ]
      exact hc
    obtain ⟨a, ha⟩ := actualCoreCollarHalfPlaneChart_cover Γ (γ i) (hprim i) (P i) (q i)
      (hform i) (hq i) δ hδ hsmall p hown
    exact ⟨_, Or.inr ⟨c, a, rfl⟩, ha⟩
  · have hint : p.val ∈ interior (deepParabolicTruncation Γ δ) := by
      by_contra hn
      exact hp ⟨subset_closure p.property, hn⟩
    exact ⟨_, Or.inl ⟨p, hint, rfl⟩,
      actualCoreInteriorHalfPlaneChart_mem_source Γ δ p hint⟩

/-- A genuine named atlas on the SAME subtype core; only its local use is intended. -/
@[instance_reducible]
def actualCoreHalfPlaneChartedSpace :
    ChartedSpace (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ) where
  atlas := actualCoreNativeHalfPlaneAtlas Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut
  chartAt p := (actualCoreNativeHalfPlaneChart_exists Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut p).choose
  mem_chart_source p := (actualCoreNativeHalfPlaneChart_exists Γ hf o F hD γ P q hprim hq hform
    hpole δ hδ hsmall hcut p).choose_spec.2
  chart_mem_atlas p := (actualCoreNativeHalfPlaneChart_exists Γ hf o F hD γ P q hprim hq hform
    hpole δ hδ hsmall hcut p).choose_spec.1

/-- The asserted differentiability order is exactly zero. -/
theorem actualCoreHalfPlaneIsManifoldZero :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 (deepParabolicTruncation Γ δ) := by
  let := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  infer_instance

end WP.Geometry.HyperbolicDirichlet
