import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspPeriodMass

/-! Integration over the full physical unit strip uses the actual
hyperbolic area at every positive height. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal ComplexConjugate

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving

private theorem full_unit_strip_coordinates :
    MeasurePreserving (fun z : ℍ => (z.re, z.im)) ((volume : Measure ℍ).restrict (horoballStrip 1 0))
      ((Cusps.horocycleMeasure.prod Cusps.heightMeasure).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2))) := by
  have hxy : Measurable (fun z : ℍ => (z.re, z.im)) := by fun_prop
  refine ⟨hxy, ?_⟩
  unfold Cusps.horocycleMeasure Cusps.heightMeasure
  rw [← restrict_Ico_eq_restrict_Icc, Measure.prod_restrict]
  ext T hT
  rw [Measure.map_apply hxy hT, Measure.restrict_apply (hxy hT), UpperHalfPlane.volume_eq_lintegral]
  have hImage : UpperHalfPlane.coe ''
      ((fun z : ℍ => (z.re, z.im)) ⁻¹' T ∩ horoballStrip 1 0) =
      Complex.measurableEquivRealProd.symm '' (T ∩ ((Ico (0 : ℝ) 1) ×ˢ Ioi 0)) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
      exact ⟨(w.re, w.im), ⟨hw, hwS⟩, rfl⟩
    · rintro ⟨p, ⟨hT', hS⟩, rfl⟩
      exact ⟨⟨⟨p.1, p.2⟩, hS.2⟩, ⟨hT', hS⟩, rfl⟩
  rw [hImage, ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    withDensity_apply _ hT, Measure.restrict_restrict hT]
  simp only [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  rfl

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

theorem full_unit_strip_integral_zero_of_cuspidal
    (j : Fin C.count) (v : ActualOperator.H Γ) (hv : v ∈ Cusps.cuspidalSubspace C)
    (k : ℝ → ℂ) (hk : Measurable k)
    (hInt : IntegrableOn (fun z : ℍ => k z.im * conj (v (OrbitSurface.projection Γ (C.scaling j • z))))
      (horoballStrip 1 0) volume) :
    (∫ z in horoballStrip 1 0, k z.im * conj (v (OrbitSurface.projection Γ (C.scaling j • z)))) = 0 := by
  let μ := Cusps.horocycleMeasure.prod Cusps.heightMeasure
  let : SFinite Cusps.horocycleMeasure := by unfold Cusps.horocycleMeasure; infer_instance
  let : SFinite Cusps.heightMeasure := by unfold Cusps.heightMeasure; infer_instance
  let R (p : ℝ × ℝ) := ENNReal.ofReal (1 / p.2 ^ 2)
  let W (p : ℝ × ℝ) := k p.2 * conj (Cusps.pullback C (v : ActualPDE.Surface Γ → ℂ) j p.1 p.2)
  have hCusp : Cusps.HasZeroConstantTerms C (v : ActualPDE.Surface Γ → ℂ) := by
    apply (Cusps.actual_cuspidalSubspace_mem_iff_zeroConstantTerms C (Lp.memLp v)).mp
    rwa [Lp.toLp_coeFn]
  have hW : AEStronglyMeasurable W μ :=
    (hk.comp measurable_snd).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (hCusp.1 j).1)
  have hWd : AEStronglyMeasurable W (μ.withDensity R) :=
    hW.mono_ac (withDensity_absolutelyContinuous _ _)
  have hEq (z : ℍ) : W (z.re, z.im) = k z.im * conj (v (OrbitSurface.projection Γ (C.scaling j • z))) := by
    have hz : Cusps.upperPoint z.re ⟨z.im, z.im_pos⟩ = z := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [Cusps.upperPoint]
    simp only [W, Cusps.pullback, dif_pos z.im_pos, Cusps.horocyclePoint, hz]
  have hWi : Integrable W (μ.withDensity R) :=
    (full_unit_strip_coordinates.integrable_comp hWd).mp
      (hInt.congr_fun (fun z _ => (hEq z).symm) (measurableSet_horoballStrip _ _))
  have hR : Measurable R := by unfold R; fun_prop
  have hRn (p : ℝ × ℝ) : 0 ≤ 1 / p.2 ^ 2 := by positivity
  have hRf : ∀ᵐ p ∂μ, R p < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hWeighted : Integrable (fun p => (1 / p.2 ^ 2) • W p) μ := by
    simpa only [R, ENNReal.toReal_ofReal (hRn _)] using
      (integrable_withDensity_iff_integrable_smul' hR hRf).mp hWi
  calc
    _ = ∫ z in horoballStrip 1 0, W (z.re, z.im) :=
      setIntegral_congr_fun (measurableSet_horoballStrip _ _) (fun z _ => (hEq z).symm)
    _ = ∫ p, W p ∂μ.withDensity R := by
      rw [← full_unit_strip_coordinates.map_eq, integral_map full_unit_strip_coordinates.measurable.aemeasurable]
      rw [full_unit_strip_coordinates.map_eq]
      exact hWd
    _ = ∫ p, (1 / p.2 ^ 2) • W p ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hR hRf]
      simp only [R, ENNReal.toReal_ofReal (hRn _)]
    _ = ∫ y, ∫ x, (1 / y ^ 2) • W (x, y) ∂Cusps.horocycleMeasure ∂Cusps.heightMeasure := by
      rw [← integral_prod_swap]
      exact integral_prod _ hWeighted.swap
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hCusp.2 j] with y hy
      have hconj : (∫ x, conj (Cusps.pullback C (v : ActualPDE.Surface Γ → ℂ) j x y)
          ∂Cusps.horocycleMeasure) = 0 := by
        rw [integral_conj, hy, map_zero]
      change (∫ x, (1 / y ^ 2 : ℝ) • (k y * conj (Cusps.pullback C (v : ActualPDE.Surface Γ → ℂ) j x y))
        ∂Cusps.horocycleMeasure) = 0
      rw [integral_smul, integral_const_mul, hconj, mul_zero, smul_zero]

end WP.V5.Stage1.EisensteinResidualClassical
