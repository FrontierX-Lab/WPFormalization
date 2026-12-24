import Papers.WP.Proof.Geometry.ActualCoreContinuousVolumeRepresentative

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff Bundle
open Set Metric Topology Filter Bundle
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicCusps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] {p : M}

theorem nativeCotop_toAlternatingMap_ne_zero (form : NativeCotopFiber p) (hω : form ≠ 0) :
    form.toAlternatingMap ≠ 0 := by
  intro h
  apply hω
  ext v
  exact congrArg (fun f : (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→ₗ[ℝ] ℝ => f v) h

/-- The orientation is the ray of an actual nonzero top covector. -/
def nativeCotopOrientation (form : NativeCotopFiber p) (hω : form ≠ 0) :
    Orientation ℝ (TangentSpace (𝓡∂ 2) p) (Fin 2) :=
  rayOfNeZero ℝ form.toAlternatingMap (nativeCotop_toAlternatingMap_ne_zero form hω)

theorem nativeCotopOrientation_of_pos_smul (α β : NativeCotopFiber p)
    (hα : α ≠ 0) (hβ : β ≠ 0) (c : ℝ) (hc : 0 < c) (heq : α = c • β) :
    nativeCotopOrientation α hα = nativeCotopOrientation β hβ := by
  apply (ray_eq_iff _ _).mpr
  have hh := congrArg ContinuousAlternatingMap.toAlternatingMap heq
  rw [ContinuousAlternatingMap.toAlternatingMap_smul] at hh
  rw [hh]
  exact SameRay.sameRay_pos_smul_left β.toAlternatingMap hc

variable [IsManifold (𝓡∂ 2) 1 M]

/-- Different subordinate partitions give the SAME orientation ray, even though
their continuous nonzero form representatives need not be equal. -/
theorem nativeCotopBlend_orientation_independent {ι : Type*} [Fintype ι]
    (e : ι → atlas (EuclideanHalfSpace 2) M) (ρ σ : PartitionOfUnity ι M)
    (hρ : ρ.IsSubordinate (fun i => (e i).val.source))
    (hσ : σ.IsSubordinate (fun i => (e i).val.source))
    (hpos : ∀ (f g : atlas (EuclideanHalfSpace 2) M) (p : M),
      p ∈ f.val.source ∩ g.val.source →
        0 < ((tangentBundleCore (𝓡∂ 2) M).coordChange f g p).det) (p : M) :
    nativeCotopOrientation (nativeCotopBlend e ρ p) (nativeCotopBlend_ne_zero e ρ hρ hpos p) =
      nativeCotopOrientation (nativeCotopBlend e σ p) (nativeCotopBlend_ne_zero e σ hσ hpos p) := by
  let f : atlas (EuclideanHalfSpace 2) M := ⟨chartAt (EuclideanHalfSpace 2) p,
    chart_mem_atlas (EuclideanHalfSpace 2) p⟩
  have hp : p ∈ f.val.source := mem_chart_source (EuclideanHalfSpace 2) p
  obtain ⟨c, hc, heq⟩ := nativeCotopBlend_positive_coefficient e ρ hρ hpos f p hp
  obtain ⟨d, hd, hdq⟩ := nativeCotopBlend_positive_coefficient e σ hσ hpos f p hp
  exact (nativeCotopOrientation_of_pos_smul _ _ _ (nativeCotopForm_ne_zero f p hp) c hc heq).trans
    (nativeCotopOrientation_of_pos_smul _ _ _ (nativeCotopForm_ne_zero f p hp) d hd hdq).symm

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


/-- At this ONE fixed original configuration, the original finite tags provide
an actual continuous nonzero cotop section, positive in every native atlas chart. -/
theorem exists_actualCoreContinuousPositiveCotop :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∃ form : (p : deepParabolicTruncation Γ δ) → NativeCotopFiber p,
      Continuous (fun p => TotalSpace.mk' NativeCotopModel p (form p)) ∧
      (∀ p, form p ≠ 0) ∧
      ∀ (f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
        (p : deepParabolicTruncation Γ δ), p ∈ f.val.source →
          ∃ c : ℝ, 0 < c ∧ form p = c • nativeCotopForm f p := by
  classical
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let : CompactSpace (deepParabolicTruncation Γ δ) :=
    isCompact_iff_compactSpace.mp (isCompact_deepParabolicTruncation Γ hf δ hδ)
  let J := ↥(actualFiniteReorientedIndexSet Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut)
  let e : J → atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ) := fun i =>
    ⟨actualReorientedNativeChart Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut i.val, ⟨i.val, i.property, rfl⟩⟩
  have hcover : ∀ p : deepParabolicTruncation Γ δ, ∃ i, p ∈ (e i).val.source := by
    intro p
    obtain ⟨i, hi, hp⟩ := actualFiniteReorientedIndexSet_cover Γ hf o F hD γ P q hprim hq
      hform hpole δ hδ hsmall hcut p
    exact ⟨⟨i, hi⟩, hp⟩
  exact exists_nativeContinuousPositiveCotop e hcover
    (actualCore_tangentBundleCore_coordChange_det_pos Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut)

/-- An actual form selected from the proved fixed-configuration construction. -/
def actualCorePositiveCotopForm :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (p : deepParabolicTruncation Γ δ) → NativeCotopFiber p :=
  (exists_actualCoreContinuousPositiveCotop Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut).choose

theorem actualCorePositiveCotopForm_spec :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    Continuous (fun p => TotalSpace.mk' NativeCotopModel p
      (actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p)) ∧
    (∀ p, actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut p ≠ 0) ∧
    ∀ (f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (p : deepParabolicTruncation Γ δ), p ∈ f.val.source →
        ∃ c : ℝ, 0 < c ∧ actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall hcut p = c • nativeCotopForm f p :=
  (exists_actualCoreContinuousPositiveCotop Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut).choose_spec

/-- Actual tangent orientations are represented by the proved continuous nonzero cotop section. -/
def actualCoreOrientationRay (p : deepParabolicTruncation Γ δ) :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    Orientation ℝ (TangentSpace (𝓡∂ 2) p) (Fin 2) := by
  letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact nativeCotopOrientation
    (actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p)
    ((actualCorePositiveCotopForm_spec Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut).2.1 p)

theorem actualCoreOrientationRay_eq_native :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∀ (f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (p : deepParabolicTruncation Γ δ) (hp : p ∈ f.val.source),
      actualCoreOrientationRay Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p =
        nativeCotopOrientation (nativeCotopForm f p) (nativeCotopForm_ne_zero f p hp) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  change ∀ (f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
    (p : deepParabolicTruncation Γ δ) (hp : p ∈ f.val.source), _
  intro f p hp
  obtain ⟨c, hc, heq⟩ := (actualCorePositiveCotopForm_spec Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut).2.2 f p hp
  exact nativeCotopOrientation_of_pos_smul _ _
    ((actualCorePositiveCotopForm_spec Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut).2.1 p) (nativeCotopForm_ne_zero f p hp) c hc heq


/-- Any subordinate partition on ANY finite family from this same actual atlas
gives the already constructed actual orientation ray. -/
theorem actualCoreOrientationRay_eq_blend :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ∀ {ι : Type} [Fintype ι]
      (e : ι → atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (ρ : PartitionOfUnity ι (deepParabolicTruncation Γ δ))
      (hsub : ρ.IsSubordinate (fun i => (e i).val.source)) (p : deepParabolicTruncation Γ δ),
      nativeCotopOrientation (nativeCotopBlend e ρ p)
        (nativeCotopBlend_ne_zero e ρ hsub
          (actualCore_tangentBundleCore_coordChange_det_pos Γ hf o F hD γ P q hprim hq
            hform hpole δ hδ hsmall hcut) p) =
        actualCoreOrientationRay Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  change ∀ {ι : Type} [Fintype ι]
    (e : ι → atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
    (ρ : PartitionOfUnity ι (deepParabolicTruncation Γ δ))
    (hsub : ρ.IsSubordinate (fun i => (e i).val.source)) (p : deepParabolicTruncation Γ δ), _
  intro ι _ e ρ hsub p
  let f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ) :=
    ⟨chartAt (EuclideanHalfSpace 2) p, chart_mem_atlas (EuclideanHalfSpace 2) p⟩
  have hp : p ∈ f.val.source := mem_chart_source (EuclideanHalfSpace 2) p
  have hpos := actualCore_tangentBundleCore_coordChange_det_pos Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut
  obtain ⟨c, hc, heq⟩ := nativeCotopBlend_positive_coefficient e ρ hsub hpos f p hp
  exact (nativeCotopOrientation_of_pos_smul _ _
    (nativeCotopBlend_ne_zero e ρ hsub hpos p) (nativeCotopForm_ne_zero f p hp) c hc heq).trans
      (actualCoreOrientationRay_eq_native Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut f p hp).symm

end WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicDirichlet

/-- ONE original joint gives the genuine continuous nonzero cotop section and its
chart- and partition-independent orientation, with all previous actual core data. -/
theorem exists_actual_core_continuous_orientation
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
      letI := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut
      (((atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ)).Finite ∧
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
        (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ)) ∧
      (Continuous (fun p => TotalSpace.mk' NativeCotopModel p
      (actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p)) ∧
    (∀ p, actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut p ≠ 0) ∧
    ∀ (f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (p : deepParabolicTruncation Γ δ), p ∈ f.val.source →
        ∃ c : ℝ, 0 < c ∧ actualCorePositiveCotopForm Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall hcut p = c • nativeCotopForm f p) ∧
      (∀ (f : atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (p : deepParabolicTruncation Γ δ) (hp : p ∈ f.val.source),
      actualCoreOrientationRay Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p =
        nativeCotopOrientation (nativeCotopForm f p) (nativeCotopForm_ne_zero f p hp)) ∧
      (∀ {ι : Type} [Fintype ι]
      (e : ι → atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ))
      (ρ : PartitionOfUnity ι (deepParabolicTruncation Γ δ))
      (hsub : ρ.IsSubordinate (fun i => (e i).val.source)) (p : deepParabolicTruncation Γ δ),
      nativeCotopOrientation (nativeCotopBlend e ρ p)
        (nativeCotopBlend_ne_zero e ρ hsub
          (actualCore_tangentBundleCore_coordChange_det_pos Γ hf o F hD γ P q hprim hq
            hform hpole δ hδ hsmall hcut) p) =
        actualCoreOrientationRay Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut p) := by
  obtain ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, hrest⟩ :=
    exists_actual_core_finite_analytic_native_atlas_inclusion Γ hf o F hD ho depthBound hBound
  refine ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, ?_⟩
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let := actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact ⟨hrest, actualCorePositiveCotopForm_spec Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualCoreOrientationRay_eq_native Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut,
    actualCoreOrientationRay_eq_blend Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut⟩

end WP.Geometry.HyperbolicDirichlet
