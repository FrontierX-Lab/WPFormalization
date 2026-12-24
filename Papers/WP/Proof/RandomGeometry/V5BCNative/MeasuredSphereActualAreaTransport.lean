import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualCarrier
import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! In the full-area clause of (Y.13), the raw and projected probabilities
live in the same rescaled original orbit surface. Their Lévy–Prokhorov
distance vanishes at the paper's shrinking distance scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open Set MeasureTheory Metric Filter WP.V5.MeasuredGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [Fintype (ParabolicCuspClass Γ)]

/-- The ambient distance on the actual augmented compact carrier scales by
s, with probability area and the original raw root unchanged. -/
def originalSphereScaledTrimPointedMeasured
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (s : ℝ) (hs : 0<s) : CompactPointedMeasured where
  toPointedMeasured := (scaleProper s hs 1 (originalSphereTrimPointedMeasured Γ o hArea).toProper).toPointedMeasured
  compact := (originalSphereTrimPointedMeasured Γ o hArea).compact
  finite := by
    change IsFiniteMeasure ((1:ℝ≥0) • (originalSphereTrimPointedMeasured Γ o hArea).measure)
    infer_instance

/-- The total raw probability of depths exceeding the square-root
threshold in the same rescaled original metric. -/
theorem original_sphere_scaled_cusp_depth_bound
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (s : ℝ) (hs : 0<s) :
    let μ := ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ)
    let T := originalSphereUnitCuspProjection Γ
    let _ : MetricSpace (OrbitSurface Γ) := positiveScaledMetric s hs
    μ {x | Real.sqrt s < dist x (T x)} ≤ ENNReal.ofReal (Real.sqrt s) := by
  let originalMetric : MetricSpace (OrbitSurface Γ) := inferInstance
  let m : MetricSpace (OrbitSurface Γ) := @positiveScaledMetric (OrbitSurface Γ) originalMetric s hs
  let δ := Real.sqrt s
  have hδ : 0<δ := Real.sqrt_pos.mpr hs
  let μ := ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ)
  let T := originalSphereUnitCuspProjection Γ
  obtain ⟨_,hTail⟩ := original_sphere_cusp_projection_depth Γ hArea
  have hD (x y : OrbitSurface Γ) : @dist (OrbitSurface Γ) m.toDist x y =
      s * @dist (OrbitSurface Γ) originalMetric.toDist x y := rfl
  let _ : MetricSpace (OrbitSurface Γ) := m
  change μ {x | δ < dist x (T x)} ≤ ENNReal.ofReal δ
  have hExp : Real.exp (-(δ/s)) ≤ δ := by
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hId : δ*(δ/s)=1 := by
      rw [←mul_div_assoc,←pow_two,Real.sq_sqrt hs.le,div_self hs.ne']
    calc
      1 = δ*(δ/s) := hId.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (δ/s)]) hδ.le
  have hTail' := hTail (δ/s) (div_nonneg hδ.le hs.le)
  have hSets : {x | δ < dist x (T x)} =
      {x | δ/s < @dist (OrbitSurface Γ) originalMetric.toDist x (T x)} := by
    ext x
    change δ < @dist (OrbitSurface Γ) m.toDist x (T x) ↔ _
    rw [hD x (T x),mul_comm s]
    exact (div_lt_iff₀ hs).symm
  rw [hSets]
  exact hTail'.trans (ENNReal.ofReal_le_ofReal hExp)

/-- Actual raw and clipped area on the same surface admit a quantitative
Lévy–Prokhorov bound. Because `exp(-sqrt(s)/s) ≤ sqrt(s)`, the projected
and full normalized areas differ by at most `sqrt(s)` in the rescaled
metric. Both models use the very same original root. -/
theorem original_sphere_full_area_lp_le_sqrt_scale
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (s : ℝ) (hs : 0<s) :
    let μ := ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ)
    let T := originalSphereUnitCuspProjection Γ
    let _ : MetricSpace (OrbitSurface Γ) := positiveScaledMetric s hs
    levyProkhorovDist μ (μ.map T) ≤ Real.sqrt s := by
  let m : MetricSpace (OrbitSurface Γ) := positiveScaledMetric s hs
  let δ := Real.sqrt s
  have hδ : 0<δ := Real.sqrt_pos.mpr hs
  let μ := ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ)
  let T := originalSphereUnitCuspProjection Γ
  obtain ⟨hT,_⟩ := original_sphere_cusp_projection_depth Γ hArea
  have hArea₀ : OrbitSurface.area Γ univ ≠ 0 :=
    (WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ).ne'
  let _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hArea₀ hArea]⟩
  let _ : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let _ : MetricSpace (OrbitSurface Γ) := m
  change levyProkhorovDist μ (μ.map T) ≤ δ
  have hBad : μ {x | δ < dist x (T x)} ≤ ENNReal.ofReal δ :=
    original_sphere_scaled_cusp_depth_bound Γ hArea s hs
  apply levyProkhorovDist_le_of_forall_le μ (μ.map T) hδ.le
  intro ε B hε hB
  rw [Measure.map_apply hT isOpen_thickening.measurableSet]
  have hSub : B ⊆ T ⁻¹' thickening ε B ∪ {x | δ < dist x (T x)} := by
    intro x hx
    by_cases h : δ < dist x (T x)
    · exact Or.inr h
    · exact Or.inl (mem_thickening_iff.mpr ⟨x,hx,
        (dist_comm (T x) x).trans_lt ((le_of_not_gt h).trans_lt hε)⟩)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add_right (hBad.trans (ENNReal.ofReal_le_ofReal hε.le)) _))

end WP.V5.Brownian
