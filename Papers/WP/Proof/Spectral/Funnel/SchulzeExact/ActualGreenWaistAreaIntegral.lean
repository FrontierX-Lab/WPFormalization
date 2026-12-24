import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenCyclicOrbital

/-! The complete original cyclic cylinder has a single physical period
and exact Lebesgue area in the signed variable used by the waist cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Function
open WP.V5.AmbientSpectral WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

/-- The true complete axial cyclic quotient uses Lebesgue measure in
the original area coordinate for either radial orientation. -/
theorem original_hyperbolic_period_signed_area_integral
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (k : ℝ)
    (hk : |k| = translationLength A) (f : ℝ → ℂ) (hf : Measurable f) (hi : Integrable f) :
    let H := Subgroup.zpowers A
    let _ : DiscreteTopology H := cyclic_discreteTopology A hA
    let _ : IsCancelSMul H ℍ := cyclic_isCancelSMul A hA
    let D := OrbitSurface.fundamentalDomain H
    IntegrableOn (fun z => f (k * (coordinates A hA z).1)) D ∧
      (∫ z in D,f (k * (coordinates A hA z).1)) = ∫ a,f a := by
  intro H hDisc hFree D
  let L := translationLength A
  have hL : 0 < L := translationLength_pos A hA
  have hk₀ : k ≠ 0 := abs_ne_zero.mp (hk.trans_ne hL.ne')
  let b (r : ℝ) := k * Real.sinh r
  let g (r : ℝ) := f (b r)
  have hB : b '' univ = univ := by
    rw [image_univ,range_eq_univ]
    intro x
    refine ⟨Real.arsinh (x/k),?_⟩
    dsimp only [b]
    rw [Real.sinh_arsinh,mul_div_cancel₀ _ hk₀]
  have hb (r : ℝ) : HasDerivWithinAt b (k * Real.cosh r) univ r :=
    ((Real.hasDerivAt_sinh r).const_mul k).hasDerivWithinAt
  have hInj : Injective b := fun x y he =>
    Real.sinh_strictMono.injective (mul_left_cancel₀ hk₀ he)
  have hAbs (r : ℝ) : |k * Real.cosh r| = L * Real.cosh r := by
    rw [abs_mul,abs_of_pos (Real.cosh_pos r),hk]
  have hTI := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun r _ => hb r) hInj.injOn f
  have hTV := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => hb r) hInj.injOn f
  rw [hB,integrableOn_univ,integrableOn_univ] at hTI
  rw [hB,setIntegral_univ,setIntegral_univ] at hTV
  simp_rw [hAbs] at hTI hTV
  have hWeighted : Integrable (fun r => (L * Real.cosh r) • g r) := hTI.mp hi
  have hG : Integrable (fun r => Real.cosh r • g r) := by
    have hScaling (r : ℝ) : L⁻¹ • ((L * Real.cosh r) • g r) = Real.cosh r • g r := by
      rw [smul_smul,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
    simpa only [← Complex.real_smul,hScaling] using hWeighted.const_mul (L⁻¹ : ℝ)
  obtain ⟨hPi,hPV⟩ := complex_green_axial_period_integral L hL g hG
  let v (q : OrbitSurface H) := f (k * Real.sinh (axialCyclicRadius A hA q))
  have hv : Measurable v := hf.comp
    (continuous_const.mul (Real.continuous_sinh.comp
      (axialCyclicRadius_continuous A hA))).measurable
  have hPull (z : ℍ) :
      v (OrbitSurface.projection H z) = f (k * (coordinates A hA z).1) := by
    change f (k * Real.sinh (axialFermiChart A hA z).1) = _
    rw [axialFermiChart_formula,Real.sinh_arsinh]
  have hFermi : (fun p => v (axialCyclicProjection A hA p)) = fun p => g p.1 := by
    funext p
    change f (k * Real.sinh (axialFermiChart A hA ((axialFermiChart A hA).symm p)).1) = _
    rw [Homeomorph.apply_symm_apply]
  have hMP := axialFullPeriod_measurePreserving A hA
  have hInt : Integrable v (OrbitSurface.area H) := by
    rw [← hMP.map_eq,integrable_map_measure hv.aestronglyMeasurable hMP.measurable.aemeasurable]
    change IntegrableOn (fun p => v (axialCyclicProjection A hA p)) fullAxialPeriod
      (physicalFermiArea L)
    rw [hFermi]
    exact hPi
  have hVal : (∫ x,v x ∂OrbitSurface.area H) = ∫ a,f a := by
    rw [← hMP.map_eq,integral_map hMP.measurable.aemeasurable hv.aestronglyMeasurable,hFermi,hPV]
    rw [← integral_smul]
    simp_rw [← mul_smul]
    exact hTV.symm
  have hFD : MeasurePreserving (OrbitSurface.projection H) (volume.restrict D)
      (OrbitSurface.area H) :=
    ⟨OrbitSurface.measurable_projection H,
      (OrbitSurface.area_eq_map_restrict H (OrbitSurface.isFundamentalDomain H)).symm⟩
  have hComp : IntegrableOn (fun z => v (OrbitSurface.projection H z)) D :=
    hFD.integrable_comp_of_integrable hInt
  have hMeas : AEStronglyMeasurable v
      (Measure.map (OrbitSurface.projection H) (volume.restrict D)) :=
    hv.aestronglyMeasurable
  have hMap := (integral_map hFD.measurable.aemeasurable hMeas).symm
  rw [hFD.map_eq] at hMap
  simp_rw [← hPull]
  exact ⟨hComp,hMap.trans hVal⟩

end WP.V5.Spectral.SchulzeExact
