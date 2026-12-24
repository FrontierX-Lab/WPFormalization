import Papers.WP.Proof.Geometry.ActualPositiveNativeTransitions
import Mathlib.Topology.Compactness.Compact

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (δ : ℝ)

/-- The original interior chart really is exp/imaginary-part of its actual covering lift. -/
theorem actualCoreInteriorHalfPlaneChart_lift (p r : deepParabolicTruncation Γ δ)
    (hp : p.val ∈ interior (deepParabolicTruncation Γ δ))
    (hr : r ∈ (actualCoreInteriorHalfPlaneChart Γ δ p hp).source) :
    nativeHalfPlanePair (actualCoreInteriorHalfPlaneChart Γ δ p hp r) =
        ActualNativePlaneKind.interior.forward
          (Complex.equivRealProdCLM (OrbitSurface.localInverse Γ
            (OrbitSurface.representative Γ p.val) r.val)) ∧
      r.val ∈ (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p.val)).source := by
  obtain ⟨x, hx, rfl⟩ := hr
  constructor
  · rw [actualCoreInteriorHalfPlaneChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · exact hx.1.2.1

/-- The actual interior inverse and its genuine open-quadrant validity are proved, not assumed. -/
theorem actualCoreInteriorHalfPlaneChart_inverse_all
    (p : deepParabolicTruncation Γ δ)
    (hp : p.val ∈ interior (deepParabolicTruncation Γ δ)) (v : EuclideanHalfSpace 2)
    (hv : v ∈ (actualCoreInteriorHalfPlaneChart Γ δ p hp).target) :
    nativeHalfPlanePair v ∈ ActualNativePlaneKind.interior.valid ∧
    ((actualCoreInteriorHalfPlaneChart Γ δ p hp).symm v).val =
      OrbitSurface.projection Γ
        (ActualNativePlaneKind.interior.upper (nativeHalfPlanePair v)) := by
  let e := actualCoreInteriorHalfPlaneChart Γ δ p hp
  let r := e.symm v
  let z := OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p.val) r.val
  obtain ⟨heq, hsrc⟩ := actualCoreInteriorHalfPlaneChart_lift Γ δ p r hp (e.map_target hv)
  have hh : nativeHalfPlanePair v = (Real.exp z.re, z.im) := by
    rw [e.right_inv hv] at heq
    exact heq
  have hz : ActualNativePlaneKind.interior.upper (nativeHalfPlanePair v) = z := by
    rw [hh]
    change UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm
      (Real.log (Real.exp z.re), z.im)) = z
    rw [Real.log_exp]
    exact UpperHalfPlane.ofComplex_apply z
  constructor
  · rw [hh]
    exact ⟨Real.exp_pos _, z.im_pos⟩
  · rw [hz]
    simpa only [OrbitSurface.localInverse_symm] using
      ((OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p.val)).left_inv hsrc).symm

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Labels retain the actual interior anchor or actual cusp/frame angular window. -/
abbrev ActualReorientedChartIndex (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) :=
  {p : deepParabolicTruncation Γ δ // p.val ∈ interior (deepParabolicTruncation Γ δ)} ⊕
    (ParabolicCuspClass Γ × ℝ)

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


def actualReorientedNativeChart : ActualReorientedChartIndex Γ δ →
    OpenPartialHomeomorph (deepParabolicTruncation Γ δ) (EuclideanHalfSpace 2)
  | .inl p => actualCoreInteriorHalfPlaneChart Γ δ p.val p.property
  | .inr (c, a) =>
    let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall.le hcut c
    actualPositiveCoreCollarHalfPlaneChart Γ (γ i) (hprim i) (P i) (q i) (hform i) (hq i)
      δ hδ hsmall a

theorem actualReorientedNativeChart_cover (p : deepParabolicTruncation Γ δ) :
    ∃ i, p ∈ (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).source := by
  obtain ⟨e, he, hp⟩ := actualCoreNativeHalfPlaneChart_exists Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut p
  rcases he with ⟨r, hr, rfl⟩ | ⟨c, a, rfl⟩
  · exact ⟨.inl ⟨r, hr⟩, hp⟩
  · exact ⟨.inr (c, a), hp⟩

theorem actualReorientedNativeChart_zero_iff (i : ActualReorientedChartIndex Γ δ)
    (p : deepParabolicTruncation Γ δ)
    (hp : p ∈ (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).source) :
    (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i p).val 0 = 0 ↔ p.val ∈ frontier (deepParabolicTruncation Γ δ) := by
  rcases i with i | ⟨c, a⟩
  · exact actualCoreNativeHalfPlaneChart_zero_iff Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut _ (Or.inl ⟨i.val, i.property, rfl⟩) p hp
  · exact actualPositiveCoreCollarHalfPlaneChart_zero_iff Γ hf _ (hprim _) _ _ (hform _)
      (hq _) δ hδ hsmall a p hp

/-- A finite family is extracted from the proved actual open cover, not supplied. -/
theorem exists_actualFiniteReorientedCharts :
    ∃ s : Finset (ActualReorientedChartIndex Γ δ),
      ∀ p : deepParabolicTruncation Γ δ, ∃ i ∈ s,
        p ∈ (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall hcut i).source := by
  classical
  let : CompactSpace (deepParabolicTruncation Γ δ) :=
    isCompact_iff_compactSpace.mp (isCompact_deepParabolicTruncation Γ hf δ hδ)
  have hc : IsCompact (univ : Set (deepParabolicTruncation Γ δ)) := isCompact_univ
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
      (fun i => (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut i).source)
      (fun i => (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut i).open_source)
      (fun p _ => mem_iUnion.mpr (actualReorientedNativeChart_cover Γ hf o F hD γ P q hprim hq
        hform hpole δ hδ hsmall hcut p))
  refine ⟨s, fun p => ?_⟩
  obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨i, hi, hp⟩


/-- This is the actual finite subcover selected from the original geometric family. -/
def actualFiniteReorientedIndexSet : Finset (ActualReorientedChartIndex Γ δ) :=
  (exists_actualFiniteReorientedCharts Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut).choose

theorem actualFiniteReorientedIndexSet_cover (p : deepParabolicTruncation Γ δ) :
    ∃ i ∈ actualFiniteReorientedIndexSet Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
      p ∈ (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut i).source :=
  (exists_actualFiniteReorientedCharts Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut).choose_spec p

/-- A separately named reoriented atlas, leaving the original C⁰ atlas untouched. -/
@[instance_reducible]
def actualFiniteReorientedChartedSpace :
    ChartedSpace (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ) where
  atlas := {e | ∃ i ∈ actualFiniteReorientedIndexSet Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut,
    e = actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut i}
  chartAt p := actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut (actualFiniteReorientedIndexSet_cover Γ hf o F hD γ P q hprim hq hform
      hpole δ hδ hsmall hcut p).choose
  mem_chart_source p := (actualFiniteReorientedIndexSet_cover Γ hf o F hD γ P q hprim hq hform
    hpole δ hδ hsmall hcut p).choose_spec.2
  chart_mem_atlas p := ⟨_, (actualFiniteReorientedIndexSet_cover Γ hf o F hD γ P q hprim hq hform
    hpole δ hδ hsmall hcut p).choose_spec.1, rfl⟩

theorem actualFiniteReorientedAtlas_finite :
    (actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut).atlas.Finite := by
  exact ((actualFiniteReorientedIndexSet Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut).finite_toSet.image
      (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut)).subset (by
          rintro e ⟨i, hi, he⟩
          exact ⟨i, hi, he.symm⟩)

theorem actualFiniteReorientedChartAt_zero_iff (p : deepParabolicTruncation Γ δ) :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (chartAt (EuclideanHalfSpace 2) p p).val 0 = 0 ↔
      p.val ∈ frontier (deepParabolicTruncation Γ δ) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  obtain ⟨i, _hi, he⟩ := chart_mem_atlas (EuclideanHalfSpace 2) p
  rw [he]
  apply actualReorientedNativeChart_zero_iff Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut i p
  rw [← he]
  exact mem_chart_source (EuclideanHalfSpace 2) p

theorem actualFiniteReorientedAtlas_boundary :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  ext p
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using
      actualFiniteReorientedChartAt_zero_iff Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut p


/-- The native formulas and original frames associated to the actual labelled charts. -/
def actualReorientedNativeKind : ActualReorientedChartIndex Γ δ → ActualNativePlaneKind
  | .inl _ => .interior
  | .inr (c, _) =>
    let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall.le hcut c
    .cusp (cuspCutHeight (q i) δ)

def actualReorientedNativeFrame : ActualReorientedChartIndex Γ δ → SL(2, ℝ)
  | .inl _ => 1
  | .inr (c, _) =>
    let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall.le hcut c
    P i

/-- No inverse formula is added to the actual atlas as a premise: both cases are proved. -/
theorem actualReorientedNativeChart_inverse_all
    (i : ActualReorientedChartIndex Γ δ) (v : EuclideanHalfSpace 2)
    (hv : v ∈ (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).target) :
    nativeHalfPlanePair v ∈ (actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).valid ∧
    ((actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).symm v).val =
      OrbitSurface.projection Γ
        (actualReorientedNativeFrame Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall hcut i •
          (actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole
            δ hδ hsmall hcut i).upper (nativeHalfPlanePair v)) := by
  rcases i with p | ⟨c, a⟩
  · simpa only [actualReorientedNativeChart, actualReorientedNativeKind,
      actualReorientedNativeFrame, one_smul] using
      actualCoreInteriorHalfPlaneChart_inverse_all Γ δ p.val p.property v hv
  · refine ⟨mem_univ _, ?_⟩
    have hh := actualPositiveCoreCollarHalfPlaneChart_inverse_all Γ _ (hprim _) _ _ (hform _)
      (hq _) δ hδ hsmall a v hv
    simpa only [actualReorientedNativeChart, actualReorientedNativeKind,
      actualReorientedNativeFrame,
      ActualNativePlaneKind.upper, ActualNativePlaneKind.inverse, cuspPlaneLift,
      ContinuousLinearEquiv.symm_apply_apply, UpperHalfPlane.ofComplex_apply,
      actualAmbientCuspMap] using hh

/-- Every actual native overlap is the restriction of a proved real-analytic map with
positive Jacobian. The deck is selected only at this overlap germ, including its boundary. -/
theorem actualReorientedNativeTransition_positive_extension
    (i j : ActualReorientedChartIndex Γ δ)
    (u : (((actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).symm.trans
      (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut j)).source)) :
    let e := actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i
    let f := actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut j
    let k := actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i
    let l := actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut j
    ∃ a : Γ,
      let A := (actualReorientedNativeFrame Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut j)⁻¹ * (a : SL(2, ℝ)) *
        actualReorientedNativeFrame Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall hcut i
      ContDiffAt ℝ ω (actualNativePlaneTransition k l A) (nativeHalfPlanePair u.val) ∧
      0 < (fderiv ℝ (actualNativePlaneTransition k l A) (nativeHalfPlanePair u.val)).det ∧
      (fun v : ((e.symm.trans f).source) => nativeHalfPlanePair ((e.symm.trans f) v.val))
        =ᶠ[𝓝 u] fun v => actualNativePlaneTransition k l A (nativeHalfPlanePair v.val) := by
  apply actualNativeTransition_positive_extension_of_lifts Γ δ
    (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut i)
    (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut j)
    (actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut i)
    (actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut j)
    (actualReorientedNativeFrame Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut i)
    (actualReorientedNativeFrame Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut j)
    (fun v hv => (actualReorientedNativeChart_inverse_all Γ hf o F hD γ P q hprim hq hform
      hpole δ hδ hsmall hcut i v hv).1)
    (fun v hv => (actualReorientedNativeChart_inverse_all Γ hf o F hD γ P q hprim hq hform
      hpole δ hδ hsmall hcut j v hv).1)
    (fun v hv => (actualReorientedNativeChart_inverse_all Γ hf o F hD γ P q hprim hq hform
      hpole δ hδ hsmall hcut i v hv).2)
    (fun v hv => (actualReorientedNativeChart_inverse_all Γ hf o F hD γ P q hprim hq hform
      hpole δ hδ hsmall hcut j v hv).2) u


/-- All members of the actual finite subatlas have genuine two-sided positive
extensions on each overlap germ. This does not differentiate the model clamp. -/
theorem actualFiniteReorientedAtlas_positive_extensions :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
      ∀ f ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        ∀ u : ((e.symm.trans f).source),
          ∃ G : (ℝ × ℝ) → ℝ × ℝ,
            ContDiffAt ℝ ω G (nativeHalfPlanePair u.val) ∧
            0 < (fderiv ℝ G (nativeHalfPlanePair u.val)).det ∧
            (fun v : ((e.symm.trans f).source) => nativeHalfPlanePair ((e.symm.trans f) v.val))
              =ᶠ[𝓝 u] fun v => G (nativeHalfPlanePair v.val) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  rintro e ⟨i, _hi, rfl⟩ f ⟨j, _hj, rfl⟩ u
  obtain ⟨a, ha⟩ := actualReorientedNativeTransition_positive_extension Γ hf o F hD
    γ P q hprim hq hform hpole δ hδ hsmall hcut i j u
  exact ⟨_, ha⟩

theorem actualFiniteReorientedAtlas_interior :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (modelWithCornersEuclideanHalfSpace 2).interior (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  rw [← ModelWithCorners.compl_boundary, actualFiniteReorientedAtlas_boundary Γ hf o F hD
    γ P q hprim hq hform hpole δ hδ hsmall hcut]
  ext p
  change p.val ∉ frontier (deepParabolicTruncation Γ δ) ↔
    p.val ∈ interior (deepParabolicTruncation Γ δ)
  constructor
  · intro hp
    by_contra hn
    exact hp ⟨subset_closure p.property, hn⟩
  · exact fun hp hb => hb.2 hp

/-- The new named boundary, with its original subspace topology, is the true ambient frontier. -/
def actualFiniteReorientedBoundaryHomeomorph :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) ≃ₜ
      frontier (deepParabolicTruncation Γ δ) := by
  letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  refine (Homeomorph.setCongr (actualFiniteReorientedAtlas_boundary Γ hf o F hD γ P q
    hprim hq hform hpole δ hδ hsmall hcut)).trans ?_
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ)).homeomorphOfSubsetRange
      (fun p hp => ⟨⟨p, (isCompact_deepParabolicTruncation Γ hf δ hδ).isClosed.frontier_subset hp⟩,
        rfl⟩)

def actualFiniteReorientedBoundaryComponentsEquiv :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ConnectedComponents ((modelWithCornersEuclideanHalfSpace 2).boundary
      (deepParabolicTruncation Γ δ)) ≃ ParabolicCuspClass Γ := by
  letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let E := actualFiniteReorientedBoundaryHomeomorph Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  have hconn (p : frontier (deepParabolicTruncation Γ δ)) : IsConnected (E ⁻¹' {p}) := by
    have he : E ⁻¹' {p} = {E.symm p} := by
      ext x
      exact E.toEquiv.eq_symm_apply.symm
    rw [he]
    exact isConnected_singleton
  exact (E.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hconn).toEquiv.trans
    (actualCoreBoundaryComponentsEquiv Γ hf δ hδ hsmall)

end WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicDirichlet

/-- ONE original retained joint supplies the finite reoriented atlas and every true
positive extension. No chart, regularity or orientation condition is an extra premise. -/
theorem exists_actual_core_finite_positive_native_atlas
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)
      (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
      (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
        inFrame (P i) (γ i) = -unipotent (q i))
      (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im}),
      δ < depthBound ∧ δ < 1 / 8 ∧
      letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut
      (atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ)).Finite ∧
      IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 (deepParabolicTruncation Γ δ) ∧
      IsCompact (deepParabolicTruncation Γ δ) ∧ ConnectedSpace (deepParabolicTruncation Γ δ) ∧
      (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) =
        Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) ∧
      (modelWithCornersEuclideanHalfSpace 2).interior (deepParabolicTruncation Γ δ) =
        Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) ∧
      Nonempty (ConnectedComponents ((modelWithCornersEuclideanHalfSpace 2).boundary
        (deepParabolicTruncation Γ δ)) ≃ ParabolicCuspClass Γ) ∧
      (∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        ∀ f ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
          ∀ u : ((e.symm.trans f).source),
            ∃ G : (ℝ × ℝ) → ℝ × ℝ,
              ContDiffAt ℝ ω G (nativeHalfPlanePair u.val) ∧
              0 < (fderiv ℝ G (nativeHalfPlanePair u.val)).det ∧
              (fun v : ((e.symm.trans f).source) =>
                nativeHalfPlanePair ((e.symm.trans f) v.val))
                =ᶠ[𝓝 u] fun v => G (nativeHalfPlanePair v.val)) := by
  obtain ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, _⟩ :=
    exists_actual_joint_cusp_collars Γ hf o F hD ho depthBound hBound
  refine ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, ?_⟩
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  refine ⟨actualFiniteReorientedAtlas_finite Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut, inferInstance, isCompact_deepParabolicTruncation Γ hf δ hδ,
    actualCoreConnectedSpace Γ hf δ hδ hsmall,
    actualFiniteReorientedAtlas_boundary Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualFiniteReorientedAtlas_interior Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    ⟨actualFiniteReorientedBoundaryComponentsEquiv Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut⟩,
    actualFiniteReorientedAtlas_positive_extensions Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut⟩

end WP.Geometry.HyperbolicDirichlet
