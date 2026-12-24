import Papers.WP.Proof.Spectral.ActualLaplacian.ActualChartLocalL2

/-! A fixed injective upstairs cutoff chart has the true quotient area
and an explicit flat L² norm bound, independent of nearby waists. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FilledWeightArea WP.Geometry.HyperbolicModel

private theorem flat_chart_measure_le_scaled_poincare {K : Set ℂ} (hK : MeasurableSet K)
    (B : ℝ) (hUpper : ∀ z ∈ K, 0 < z.im) (hHeight : ∀ z ∈ K, z.im ≤ B) :
    volume.restrict K ≤ ENNReal.ofReal (B ^ 2) •
      (volume.restrict K).withDensity (fun z : ℂ => ENNReal.ofReal (1 / z.im ^ 2)) := by
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  change volume.restrict K ≤ ENNReal.ofReal (B ^ 2) • (volume.restrict K).withDensity ρ
  rw [← withDensity_smul _ hρ]
  conv_lhs => rw [← one_smul ℝ≥0∞ (volume.restrict K),← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hK] with z hz
  have hQ : (1 : ℝ) ≤ B ^ 2 * (1 / z.im ^ 2) := by
    rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos (hUpper z hz)),one_mul]
    exact pow_le_pow_left₀ (hUpper z hz).le (hHeight z hz) 2
  change 1 ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (1 / z.im ^ 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg B),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hQ

/-- The exact Poincaré density of an arbitrary injective lifted chart
projects to the original quotient measure. -/
theorem literal_cutoff_chart_area_measurePreserving (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {K : Set ℂ} (hK : MeasurableSet K)
    (hUpper : ∀ z ∈ K, 0 < z.im)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' K)) :
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    MeasurePreserving q
      ((volume.restrict K).withDensity (fun z : ℂ => ENNReal.ofReal (1 / z.im ^ 2)))
      ((ActualPDE.surfaceArea Γ).restrict (q '' K)) := by
  let π := OrbitSurface.projection Γ
  let q := π ∘ UpperHalfPlane.ofComplex
  let A := UpperHalfPlane.coe ⁻¹' K
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let ν := (volume.restrict K).withDensity ρ
  have hA : MeasurableSet A := UpperHalfPlane.measurable_coe hK
  have hπ := OrbitSurface.measurePreserving_projection_area_restrict Γ hA hInj
  have hKUpper : K ⊆ {z : ℂ | 0 < z.im} := fun z hz => hUpper z hz
  have hMap : Measure.map UpperHalfPlane.coe (volume.restrict A) = ν := by
    have hc : MeasurePreserving UpperHalfPlane.coe (volume : Measure ℍ)
        ((volume.withDensity ρ).restrict {z : ℂ | 0 < z.im}) :=
      ⟨UpperHalfPlane.measurable_coe,original_upperplane_area_map⟩
    have hh := (hc.restrict_preimage hK).map_eq
    rw [Measure.restrict_restrict hK,inter_eq_left.mpr hKUpper,restrict_withDensity hK] at hh
    exact hh
  have hInv (z : ℍ) : q (z : ℂ) = π z := by simp [q,UpperHalfPlane.ofComplex_apply]
  have hImage : π '' A = q '' K := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z : ℂ),hz,hInv z⟩
    · rintro ⟨z,hz,rfl⟩
      let w : ℍ := ⟨z,hUpper z hz⟩
      exact ⟨w,hz,(hInv w).symm⟩
  have hMeas : Measurable q := (OrbitSurface.measurable_projection Γ).comp
    original_ofComplex_measurable
  have hComp : q ∘ UpperHalfPlane.coe = π := funext hInv
  refine ⟨hMeas,?_⟩
  change Measure.map q ν = (ActualPDE.surfaceArea Γ).restrict (q '' K)
  rw [← hMap,Measure.map_map hMeas UpperHalfPlane.measurable_coe,hComp,← hImage]
  exact hπ.map_eq

/-- Original quotient almost-everywhere identities pull back to the
physical flat chart through the true Poincaré density. -/
theorem literal_cutoff_chart_projection_quasiMeasurePreserving (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {K : Set ℂ} (hK : MeasurableSet K)
    (B : ℝ) (hUpper : ∀ z ∈ K, 0 < z.im) (hHeight : ∀ z ∈ K, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' K)) :
    Measure.QuasiMeasurePreserving (OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex)
      (volume.restrict K) (ActualPDE.surfaceArea Γ) :=
  (literal_cutoff_chart_area_measurePreserving Γ hK hUpper hInj).quasiMeasurePreserving.mono
    (Measure.absolutelyContinuous_of_le_smul (flat_chart_measure_le_scaled_poincare hK B hUpper
      hHeight)) Measure.restrict_le_self.absolutelyContinuous

/-- Pullback to the same flat chart costs at most its physical upper
height. The bounded map applies to arbitrary actual L² representatives. -/
theorem literal_cutoff_chart_flat_lp_bound (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {K : Set ℂ} (hK : MeasurableSet K)
    (B : ℝ) (hB : 0 ≤ B) (hUpper : ∀ z ∈ K, 0 < z.im) (hHeight : ∀ z ∈ K, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' K))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    let g := f ∘ OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    MemLp g 2 (volume.restrict K) ∧ eLpNorm g 2 (volume.restrict K) ≤
      ENNReal.ofReal B * eLpNorm f 2 (ActualPDE.surfaceArea Γ) := by
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let g := f ∘ q
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let ν := (volume.restrict K).withDensity ρ
  have hDom : volume.restrict K ≤ ENNReal.ofReal (B ^ 2) • ν := by
    exact flat_chart_measure_le_scaled_poincare hK B hUpper hHeight
  have hPres := literal_cutoff_chart_area_measurePreserving Γ hK hUpper hInj
  have hLocal := hf.mono_measure (Measure.restrict_le_self (s := q '' K))
  have hg : MemLp g 2 ν := hLocal.comp_measurePreserving hPres
  refine ⟨hg.of_measure_le_smul ENNReal.ofReal_ne_top hDom,?_⟩
  have hNorm := eLpNorm_le_of_measure_le_smul (f := g) (p := 2) hDom
  have hFactor : (ENNReal.ofReal (B ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal B := by
    rw [ENNReal.ofReal_pow hB,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hNormEq : eLpNorm g 2 ν = eLpNorm f 2 ((ActualPDE.surfaceArea Γ).restrict (q '' K)) :=
    eLpNorm_comp_measurePreserving hLocal.aestronglyMeasurable hPres
  rw [hFactor,smul_eq_mul,hNormEq] at hNorm
  refine hNorm.trans ?_
  gcongr
  exact Measure.restrict_le_self

end WP.V5.Spectral.SchulzeExact
