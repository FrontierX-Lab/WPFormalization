import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralChartCutoffOperator

/-! The adjoint chart cutoff is an original compactly supported test.
Its factor is the ratio of the flat and Poincaré measures. -/

noncomputable section
set_option autoImplicit false

open Complex Filter InnerProductSpace MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

/-- The adjoint of the true flat chart readout is represented on the
original quotient by the reciprocal area density times its conjugate
cutoff. The compact lift condition is explicit so it can be proved by
the actual local graph transport. -/
theorem actual_chart_cutoff_adjoint_of_compact_lift (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B : ℝ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η f : ℂ → ℂ) (hη : Measurable η) (hf : Measurable f)
    (U : ActualPDE.L2Space Γ →L[ℂ] Lp ℂ 2 squareTorusMeasure) (v : Lp ℂ 2 squareTorusMeasure)
    (g : ActualPDE.Surface Γ → ℂ) (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ u : ActualPDE.L2Space Γ, U u =ᵐ[squareTorusMeasure] fun t => η (p t) * u (q (p t)))
    (hV : v =ᵐ[squareTorusMeasure] f ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (hImage : MeasurableSet ((OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) ''
      physicalHalfOpenSquare c δ))
    (hSupport : ∀ x ∉ (OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) ''
      physicalHalfOpenSquare c δ, g x = 0)
    (hG : ∀ z ∈ physicalHalfOpenSquare c δ, g ((OrbitSurface.projection Γ ∘
      UpperHalfPlane.ofComplex) z) = (((δ ^ 2)⁻¹ * z.im ^ 2 : ℝ) : ℂ) * conj (η z) * f z) :
    U.adjoint v = hg.toLp g := by
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let K := physicalHalfOpenSquare c δ
  let μ := volume.restrict K
  let area := ActualPDE.surfaceArea Γ
  let ρ (z : ℂ) : ℝ≥0 := Real.toNNReal (1 / z.im ^ 2)
  let ν := μ.withDensity (fun z => (ρ z : ℝ≥0∞))
  let m := squareTorusMeasure
  let a : ℝ := (δ ^ 2)⁻¹
  let τ : ℝ≥0∞ := ENNReal.ofReal a
  let T := q '' K
  have hK := measurableSet_physicalHalfOpenSquare c δ hδ
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hP : MeasurePreserving p m (τ • μ) :=
    (measurePreserving_affinePhysicalSquare c δ hδ).comp measurePreserving_compactTorusSquareReadout
  have hQ : MeasurePreserving q ν (area.restrict T) :=
    literal_cutoff_chart_area_measurePreserving Γ hK hUpper hInj
  have hQ' := literal_cutoff_chart_projection_quasiMeasurePreserving Γ hK B hUpper hHeight hInj
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  let X (z : ℂ) : ℂ := conj (f z) * (η z * u (q z))
  let Y (x : ActualPDE.Surface Γ) : ℂ := conj (g x) * u x
  have hX : AEStronglyMeasurable X μ :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
    (hη.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hQ'))
  have hY : AEStronglyMeasurable Y area :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)
  have hW : (fun z => ρ z • Y (q z)) =ᵐ[μ] fun z => a • X z := by
    filter_upwards [ae_restrict_mem hK] with z hz
    have hy : 0 < z.im := hUpper hz
    dsimp only [Y]
    rw [hG z hz]
    rw [NNReal.smul_def]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj,Complex.real_smul,ρ,X,a,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / z.im ^ 2)]
    have hZ : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    push_cast
    field_simp [hZ]
  calc
    _ = ∫ t, X (p t) ∂m := by
      apply integral_congr_ae
      filter_upwards [hU u,hV] with t ht hv
      rw [ht,hv,RCLike.inner_apply]
      exact mul_comm _ _
    _ = ∫ z, X z ∂(τ • μ) := by
      have hMap : AEStronglyMeasurable X (Measure.map p m) :=
        hP.map_eq.symm ▸ hX.mono_ac Measure.smul_absolutelyContinuous
      have hIntegral := integral_map (μ := m) (φ := p) (f := X) hP.measurable.aemeasurable hMap
      rw [hP.map_eq] at hIntegral
      exact hIntegral.symm
    _ = ∫ z, a • X z ∂μ := by rw [integral_smul_measure,integral_smul,ENNReal.toReal_ofReal (by positivity)]
    _ = ∫ z, ρ z • Y (q z) ∂μ := integral_congr_ae hW.symm
    _ = ∫ z, Y (q z) ∂ν := (integral_withDensity_eq_integral_smul hρ _).symm
    _ = ∫ x, Y x ∂(area.restrict T) := by
      have hMap : AEStronglyMeasurable Y (Measure.map q ν) :=
        hQ.map_eq.symm ▸ hY.mono_ac Measure.restrict_le_self.absolutelyContinuous
      have hIntegral := integral_map (μ := ν) (φ := q) (f := Y) hQ.measurable.aemeasurable hMap
      rw [hQ.map_eq] at hIntegral
      exact hIntegral.symm
    _ = ∫ x, Y x ∂area := by
      rw [← integral_indicator hImage]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        by_cases hx : x ∈ T
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          simp [Y,hSupport x hx])
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx,RCLike.inner_apply]
      exact mul_comm _ _

end WP.V5.Spectral.SchulzeExact
