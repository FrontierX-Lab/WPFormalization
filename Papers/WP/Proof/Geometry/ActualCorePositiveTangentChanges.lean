import Papers.WP.Proof.Geometry.ActualCoreAmbientAnalyticInclusion
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff Bundle
open Set Metric Topology Filter Bundle
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicCusps

/-- The true overlap is a neighbourhood inside range I, so its derivative is
exactly the range-I derivative used in the actual tangent bundle. -/
theorem nativeHalfPlane_overlap_fderivWithin_eq_range
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2))
    (u : EuclideanHalfSpace 2) (hu : u ∈ T.source) :
    fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm)
        ((𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2)) ((𝓡∂ 2) u) =
      fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) u) := by
  have hn : (𝓡∂ 2).symm ⁻¹' T.source ∈ 𝓝 ((𝓡∂ 2) u) :=
    (T.open_source.preimage (𝓡∂ 2).continuous_symm).mem_nhds
      (by simpa only [mem_preimage, ModelWithCorners.left_inv] using hu)
  rw [inter_comm, fderivWithin_inter hn]

end WP.Geometry.HyperbolicCusps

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


/-- Every true tangent-bundle change of the frozen native atlas has positive
real determinant, including points of the actual boundary. -/
theorem actualCore_tangentBundleCore_coordChange_det_pos :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∀ (e f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (p : deepParabolicTruncation Γ δ), p ∈ e.val.source ∩ f.val.source →
      0 < ((tangentBundleCore (𝓡∂ 2) (deepParabolicTruncation Γ δ)).coordChange e f p).det := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  change ∀ (e f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
    (p : deepParabolicTruncation Γ δ), p ∈ e.val.source ∩ f.val.source → _
  intro e f p hp
  let T := e.val.symm.trans f.val
  have hu : e.val p ∈ T.source :=
    ⟨e.val.map_source hp.1, by
      simpa only [mem_preimage, OpenPartialHomeomorph.symm_symm, e.val.left_inv hp.1]
        using hp.2⟩
  have hz : (𝓡∂ 2) (e.val p) ∈ (𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2) :=
    ⟨by simpa only [mem_preimage, ModelWithCorners.left_inv] using hu, mem_range_self _⟩
  have hh := (actualFiniteReorientedAtlas_analyticOn_positiveWithin Γ hf o F hD γ P q
    hprim hq hform hpole δ hδ hsmall hcut e.val e.property f.val f.property).2 _ hz
  rw [nativeHalfPlane_overlap_fderivWithin_eq_range T (e.val p) hu] at hh
  exact hh

end WP.Geometry.HyperbolicDirichlet
