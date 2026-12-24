import Papers.WP.Proof.Geometry.ActualFiniteNativeAnalyticManifold

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicCusps

/-- The existing explicit lift is analytic at its proved valid points. -/
theorem ActualNativePlaneKind.upper_realAnalyticAt (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ω k.upper v := by
  have hi : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω UpperHalfPlane.ofComplex
      (Complex.equivRealProdCLM.symm (k.inverse v)) :=
    real_contMDiffAt_of_complex
      (UpperHalfPlane.contMDiffAt_ofComplex (k.inverse_im_pos v hv))
  have hc : ContDiffAt ℝ ω (Complex.equivRealProdCLM.symm ∘ k.inverse) v :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v (k.inverse_realAnalyticAt v hv)
  exact ContMDiffAt.comp (f := Complex.equivRealProdCLM.symm ∘ k.inverse)
    v hi hc.contMDiffAt

/-- The original ambient projection in either explicit native coordinate formula. -/
def actualNativeAmbientMap (Γ : Subgroup SL(2, ℝ)) (k : ActualNativePlaneKind)
    (P : SL(2, ℝ)) (v : ℝ × ℝ) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (P • k.upper v)

theorem actualNativeAmbientMap_realAnalyticAt (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (k : ActualNativePlaneKind) (P : SL(2, ℝ)) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ω (actualNativeAmbientMap Γ k P) v := by
  have hk := k.upper_realAnalyticAt v hv
  have hP := real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp)
      (k.upper v))
  have hπ := real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ (P • k.upper v))
  exact hπ.comp v (hP.comp v hk)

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


/-- Inclusion of the actual core into the original ambient orbit surface is real
analytic for the same frozen finite native atlas, including its genuine boundary. -/
theorem actualFiniteReorientedCoreInclusion_realAnalytic :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ω
      (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  change ∀ p : deepParabolicTruncation Γ δ,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ω Subtype.val p
  intro p
  rw [contMDiffAt_iff_source]
  obtain ⟨i, _hi, he⟩ := chart_mem_atlas (EuclideanHalfSpace 2) p
  let e := actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut i
  let k := actualReorientedNativeKind Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut i
  let A := actualReorientedNativeFrame Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut i
  let I := 𝓡∂ 2
  let L := nativeHalfPlaneModelEquiv
  have hp : p ∈ e.source := by
    change p ∈ (actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i).source
    rw [← he]
    exact mem_chart_source (EuclideanHalfSpace 2) p
  have ht := e.map_source hp
  have hv : nativeHalfPlanePair (e p) ∈ k.valid :=
    (actualReorientedNativeChart_inverse_all Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i (e p) ht).1
  have hA := actualNativeAmbientMap_realAnalyticAt Γ k A (nativeHalfPlanePair (e p)) hv
  have hF : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ω
      (actualNativeAmbientMap Γ k A ∘ L) (I (e p)) :=
    hA.comp (I (e p)) L.contDiff.contMDiff.contMDiffAt
  have hEq : (Subtype.val ∘ (e.extend I).symm) =ᶠ[𝓝[range I] (I (e p))]
      (actualNativeAmbientMap Γ k A ∘ L) := by
    filter_upwards [I.image_mem_nhdsWithin (e.open_target.mem_nhds ht)] with z hz
    obtain ⟨v, hv, rfl⟩ := hz
    change (e.symm (I.symm (I v))).val = actualNativeAmbientMap Γ k A (L (I v))
    rw [I.left_inv]
    exact (actualReorientedNativeChart_inverse_all Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i v hv).2
  have hWithin := hF.contMDiffWithinAt.congr_of_eventuallyEq_of_mem hEq (mem_range_self _)
  simpa only [extChartAt, he, OpenPartialHomeomorph.extend_coe, Function.comp_apply] using hWithin

end WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicDirichlet

/-- The analytic inclusion and analytic finite atlas use ONE original joint,
with all ordinary geometric data, actual boundary and positive transitions retained. -/
theorem exists_actual_core_finite_analytic_native_atlas_inclusion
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
      ((atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ)).Finite ∧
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
                =ᶠ[𝓝 u] fun v => G (nativeHalfPlanePair v.val))) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ω
        (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ) := by
  obtain ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, hrest⟩ :=
    exists_actual_core_finite_analytic_native_atlas Γ hf o F hD ho depthBound hBound
  refine ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, ?_⟩
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact ⟨hrest, actualFiniteReorientedCoreInclusion_realAnalytic Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut⟩

end WP.Geometry.HyperbolicDirichlet
