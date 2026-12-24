import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualProjection
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! The actual finite WP carrier of (Y.13). The same original clipping
projection supplies compactness, the normalized area law, and the original
root, which is kept even when it is inside a removed cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open Set MeasureTheory Metric WP.V5.MeasuredGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [Fintype (ParabolicCuspClass Γ)]

private theorem original_sphere_projection_measurable :
    Measurable (originalSphereUnitCuspProjection Γ) := by
  obtain ⟨_,_,hT,_,_,_,_,_,_,_⟩ := (Classical.choose_spec (Classical.choose_spec
    (actual_complete_unit_cusp_framed_displacement_tail Γ))).choose_spec
  exact hT

/-- The retained set is the genuine truncation at the unit-horocycle
threshold. The identity uses the same chosen original framed projection
as its normalized displacement estimate. -/
theorem original_sphere_retained_range :
    range (originalSphereUnitCuspProjection Γ) =
      deepParabolicTruncation Γ (Real.arsinh (1/2)) := by
  let H := actual_complete_unit_cusp_framed_displacement_tail Γ
  let g := H.choose
  let P := H.choose_spec.choose
  obtain ⟨hClass,hFrame,_,_,_,hRange,_,_,_,_⟩ := (H.choose_spec.choose_spec).choose_spec
  change range (originalSphereUnitCuspProjection Γ) =
      (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ at hRange
  let e := Real.arsinh (1/2)
  have he : 0<e := Real.arsinh_pos_iff.mpr (by norm_num)
  have hEach (c : ParabolicCuspClass Γ) :
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1) =
        cuspClassRegionAt Γ e c := by
    have hStrip := projection_image_cuspPeriodStrip Γ (g c).val (P c) 1 e (by norm_num) he (hFrame c)
    unfold cuspPeriodStrip at hStrip
    have hHeight : |(1:ℝ)| / (2 * Real.sinh e) = 1 := by
      rw [abs_one,Real.sinh_arsinh]
      norm_num
    rw [hHeight,abs_one] at hStrip
    have hRegion : cuspClassRegionAt Γ e c = cuspRegion Γ e (g c).val :=
      (congrArg (cuspClassRegionAt Γ e) (hClass c)).symm.trans (cuspClassRegionAt_mk Γ e (g c))
    exact hStrip.trans hRegion.symm
  rw [hRange,deepParabolicTruncation,parabolicThinPart_eq_cuspClassRegions]
  congr 1
  exact congrArg iUnion (funext hEach)

theorem original_sphere_retained_isCompact (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    IsCompact (range (originalSphereUnitCuspProjection Γ)) := by
  rw [original_sphere_retained_range]
  exact isCompact_deepParabolicTruncation Γ hArea _
    (Real.arsinh_pos_iff.mpr (by norm_num))

def originalSphereTrimCarrier (o : OrbitSurface Γ) : Set (OrbitSurface Γ) :=
  range (originalSphereUnitCuspProjection Γ) ∪ {o}

def originalSphereTrimProjection (o : OrbitSurface Γ) :
    OrbitSurface Γ → originalSphereTrimCarrier Γ o :=
  fun x => ⟨originalSphereUnitCuspProjection Γ x,Or.inl (mem_range_self x)⟩

theorem original_sphere_trim_projection_measurable (o : OrbitSurface Γ) :
    Measurable (originalSphereTrimProjection Γ o) :=
  (original_sphere_projection_measurable Γ).subtype_mk

/-- The original probability area, pushed by the actual geometry projection
to the compact augmented carrier. -/
def originalSphereTrimProbability (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    ProbabilityMeasure (originalSphereTrimCarrier Γ o) :=
  ⟨(((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ)).map (originalSphereTrimProjection Γ o),by
    apply (Measure.isProbabilityMeasure_map_iff
      (original_sphere_trim_projection_measurable Γ o).aemeasurable).mpr
    constructor
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
      (WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ).ne' hArea]⟩

/-- The actual compact rooted measured space of (Y.13) before positive
distance scaling. Its root is the original area sample in the ambient
surface rather than its projection. -/
def originalSphereTrimPointedMeasured (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    CompactPointedMeasured where
  Carrier := originalSphereTrimCarrier Γ o
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨o,Or.inr rfl⟩
  measure := (originalSphereTrimProbability Γ o hArea).toMeasure
  compact := isCompact_iff_compactSpace.mp
    ((original_sphere_retained_isCompact Γ hArea).union (isCompact_singleton (x:=o)))
  finite := inferInstance

/-- Viewed on the original surface, the compact measure is exactly the
normalized projected area `Ā/A_n`, including the boundary component in
(21.1). The same projection and framed cusp widths occur throughout. -/
theorem original_sphere_trim_measure_pushforward
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    let A := OrbitSurface.area Γ
    let T := originalSphereUnitCuspProjection Γ
    (originalSphereTrimPointedMeasured Γ o hArea).measure.map
        (Subtype.val : originalSphereTrimCarrier Γ o → OrbitSurface Γ) =
      ((A univ)⁻¹ • A).map T ∧
    ∃ P : ParabolicCuspClass Γ → SL(2,ℝ),
      ((A univ)⁻¹ • A).map T =
        (A univ)⁻¹ • (A.restrict (range T) +
          Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num))) := by
  intro A T
  constructor
  · change Measure.map Subtype.val (Measure.map (originalSphereTrimProjection Γ o) ((A univ)⁻¹ • A)) = _
    rw [Measure.map_map measurable_subtype_coe (original_sphere_trim_projection_measurable Γ o)]
    rfl
  · let H := actual_complete_unit_cusp_framed_displacement_tail Γ
    obtain ⟨_,_,_,_,_,_,_,_,_,hPush⟩ := (H.choose_spec.choose_spec).choose_spec
    refine ⟨H.choose_spec.choose,?_⟩
    exact (Measure.map_smul (A univ)⁻¹ (μ:=A) (f:=T)
      (original_sphere_projection_measurable Γ).aemeasurable).trans
        (congrArg ((A univ)⁻¹ • ·) hPush)

/-- Adding the same raw root changes the Hausdorff term by at most its
actual projection depth, with all distances in the original ambient
metric. -/
theorem original_sphere_trim_root_hausdorff_le (o : OrbitSurface Γ) :
    hausdorffDist (range (originalSphereUnitCuspProjection Γ))
      (originalSphereTrimCarrier Γ o) ≤ dist o (originalSphereUnitCuspProjection Γ o) := by
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · intro x hx
    exact ⟨x,Or.inl hx,by simp⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨x,hx,by simp⟩
    · have he : x = o := mem_singleton_iff.mp hx
      subst x
      exact ⟨originalSphereUnitCuspProjection Γ o,mem_range_self o,le_rfl⟩

end WP.V5.Brownian
