import Papers.WP.Proof.Spectral.ActualLaplacian.ContinuousGraphEvaluation
import Papers.WP.Proof.Spectral.Cusps.CuspSplit

/-! Width-one horocycle averages are bounded linear readouts of the original graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped Topology MatrixGroups UpperHalfPlane BoundedContinuousFunction ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private lemma actual_horocyclePoint_continuous (c : SL(2, ℝ)) (y : {y : ℝ // 0 < y}) :
    Continuous (fun t : ℝ => Cusps.horocyclePoint Γ c t y) := by
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (isometry_smul ℍ c).continuous.comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun t : ℝ => (t : ℂ) + ((y.val : ℝ) : ℂ) * Complex.I)
  exact Complex.continuous_ofReal.add continuous_const

/-- The integral on the literal height-y physical period interval is a bounded graph functional. -/
theorem exists_actual_graph_horocycle_average
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (c : SL(2, ℝ)) (y : {y : ℝ // 0 < y}) :
    ∃ L : (laplacian Γ hG).graph →L[ℂ] ℂ,
      ∀ x : (laplacian Γ hG).graph, ∀ u : ActualPDE.Surface Γ → ℂ, Continuous u →
        u =ᵐ[ActualPDE.surfaceArea Γ] ((x.val.1 : ActualPDE.L2Space Γ) : ActualPDE.Surface Γ → ℂ) →
          L x = ∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ c t y) := by
  let S := Icc (0 : ℝ) 1
  let K := ↥S
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let γ (t : K) := Cusps.horocyclePoint Γ c t.val y
  have hγ : Continuous γ := (actual_horocyclePoint_continuous Γ c y).comp continuous_subtype_val
  obtain ⟨T, hT⟩ := exists_actual_graph_compact_pullback Γ hG hArea hγ
  let μ : Measure K := volume
  have : IsFiniteMeasure μ := by
    have hMP : MeasurePreserving ((↑) : K → ℝ) μ (volume.restrict S) :=
      measurePreserving_subtype_coe measurableSet_Icc
    have he := congrArg (fun m : Measure ℝ => m univ) hMP.map_eq
    rw [Measure.map_apply hMP.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at he
    constructor
    rw [he]
    exact isCompact_Icc.measure_lt_top
  let J := (L1.integralCLM' (μ := μ) (E := ℂ) ℂ).comp
    (BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ)
  refine ⟨J.comp T, fun x u hu ha => ?_⟩
  calc
    _ = ∫ t : K, ((BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ (T x)) : K → ℂ) t ∂μ := by
      rw [ContinuousLinearMap.comp_apply]
      change L1.integralCLM' ℂ ((BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ) (T x)) = _
      rw [← L1.integral_eq' ℂ]
      exact L1.integral_eq_integral _
    _ = ∫ t : K, (T x) t ∂μ :=
      integral_congr_ae (BoundedContinuousFunction.coeFn_toLp (𝕜 := ℂ) 1 μ (T x))
    _ = ∫ t : K, u (γ t) ∂μ := integral_congr_ae (.of_forall (hT x u hu ha))
    _ = _ := integral_subtype measurableSet_Icc (fun t => u (Cusps.horocyclePoint Γ c t y))

#print axioms exists_actual_graph_horocycle_average

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
