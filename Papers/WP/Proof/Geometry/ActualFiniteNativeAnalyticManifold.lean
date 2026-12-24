import Papers.WP.Proof.Geometry.ActualHalfPlaneAnalyticGermGlue
import Papers.WP.Proof.Geometry.ActualFinitePositiveAtlas

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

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


/-- True model-within analyticity and positive within determinant of every pair
of charts in the SAME already constructed finite reoriented atlas. -/
theorem actualFiniteReorientedAtlas_analyticOn_positiveWithin :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
      ∀ f ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        let T := e.symm.trans f
        let S := (𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2)
        ContDiffOn ℝ ω ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S ∧
          ∀ z ∈ S, 0 < (fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S z).det := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  intro e he f hf'
  exact nativeHalfPlane_analyticOn_positiveWithin_of_germs (e.symm.trans f)
    (actualFiniteReorientedAtlas_positive_extensions Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut e he f hf')

/-- Analytic compatibility is proved for the frozen named atlas, without replacing
its chartAt choice, finite family or original subspace topology. -/
theorem actualFiniteReorientedCoreIsManifoldAnalytic :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    IsManifold (𝓡∂ 2) ω (deepParabolicTruncation Γ δ) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  apply isManifold_of_contDiffOn (𝓡∂ 2) ω (deepParabolicTruncation Γ δ)
  intro e f he hf'
  exact (actualFiniteReorientedAtlas_analyticOn_positiveWithin Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut e he f hf').1

/-- The actual native changes now belong to Mathlib's analytic structure groupoid. -/
theorem actualFiniteReorientedAtlas_analyticGroupoid :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
      ∀ f ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        e.symm.trans f ∈ contDiffGroupoid ω (𝓡∂ 2) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  intro e he f hf'
  exact StructureGroupoid.compatible (contDiffGroupoid ω (𝓡∂ 2)) he hf'

/-- In particular the exact same atlas genuinely supplies the requested C¹ instance. -/
theorem actualFiniteReorientedCoreIsManifoldOne :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    IsManifold (𝓡∂ 2) 1 (deepParabolicTruncation Γ δ) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω by simp)

end WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicDirichlet

/-- The same single original joint and finite subcover, now with a proved analytic
manifold. All original ordinary group/area/depth conditions are retained. -/
theorem exists_actual_core_finite_analytic_native_atlas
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
      IsManifold (modelWithCornersEuclideanHalfSpace 2) ω (deepParabolicTruncation Γ δ) ∧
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
  obtain ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, hrest⟩ :=
    exists_actual_core_finite_positive_native_atlas Γ hf o F hD ho depthBound hBound
  refine ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, ?_⟩
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact ⟨hrest.1, actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut, hrest.2.2⟩

end WP.Geometry.HyperbolicDirichlet
