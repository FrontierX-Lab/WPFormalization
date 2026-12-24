import Papers.WP.Proof.Spectral.Funnel.Energy.CuspZeroModeObservation
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ProjectedPeriodBand
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! The physical area average on the exact unit-depth cusp annulus in
(K.20). Its angular lower estimate follows from the actual zero mode. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem framed_annulus_integral_of_integrable
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (P : SL(2,ℝ))
    (hFrame : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (Y Z : ℝ) (hDepth : 1/(2*Real.sinh (1/4))<Y) (hY : 0<Y)
    (f : ActualPDE.Surface Γ→ℝ)
    (hf : IntegrableOn f (physicalCuspAnnulus Γ P Y Z) (ActualPDE.surfaceArea Γ)) :
    let W (y : ℝ) := (1/y^2)*
      ∫ t in Ico (0:ℝ) 1, f (OrbitSurface.projection Γ
        (P • logarithmicCuspPoint Y hY (Real.log (y/Y),t)))
    IntegrableOn W (Icc Y Z) ∧
      (∫ x in physicalCuspAnnulus Γ P Y Z, f x ∂ActualPDE.surfaceArea Γ) =
        ∫ y in Icc Y Z, W y := by
  dsimp only
  let R := (Ico (0:ℝ) 1) ×ˢ Icc Y Z
  let W (p : ℝ×ℝ) := f (OrbitSurface.projection Γ
    (P • logarithmicCuspPoint Y hY (Real.log (p.2/Y),p.1)))
  let xy (z : ℍ) := (z.re,z.im)
  let μ₁ := (volume:Measure ℝ).restrict (Ico 0 1)
  let μ₂ := (volume:Measure ℝ).restrict (Icc Y Z)
  obtain ⟨_,_,hP⟩ := physical_annulus_measure_dictionary Γ γ hγ P hFrame Y Z hDepth
  have hF (z : ℍ) : logarithmicCuspPoint Y hY (Real.log (z.im/Y),z.re)=z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · change Y*Real.exp (Real.log (z.im/Y))=z.im
      rw [Real.exp_log (div_pos z.im_pos hY)]
      field_simp
  have hPull (z : ℍ) : W (xy z)=f (OrbitSurface.projection Γ (P • z)) := by
    dsimp only [W,xy]
    rw [hF]
  have hCoord : MeasurePreserving xy ((volume:Measure ℍ).restrict (physicalPeriodBand Y Z))
      (((volume.prod volume).restrict R).withDensity (fun p : ℝ×ℝ=>ENNReal.ofReal (1/p.2^2))) :=
    ⟨by unfold xy; fun_prop,physical_period_area_map Y Z hY⟩
  have hEmb : MeasurableEmbedding xy :=
    Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
  have hW : Integrable W (((volume.prod volume).restrict R).withDensity
      (fun p : ℝ×ℝ=>ENNReal.ofReal (1/p.2^2))) := by
    apply (hCoord.integrable_comp_emb hEmb).mp
    exact (hP.integrable_comp_of_integrable hf).congr (Eventually.of_forall (fun z=>(hPull z).symm))
  have hD := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp hW
  have hNonneg (p : ℝ×ℝ) : 0≤1/p.2^2 := by positivity
  have hWeight : Integrable (fun p : ℝ×ℝ=>(1/p.2^2)*W p) (μ₁.prod μ₂) := by
    simpa only [μ₁,μ₂,Measure.prod_restrict,ENNReal.toReal_ofReal (hNonneg _),smul_eq_mul] using hD
  have hYInt := hWeight.integral_prod_right
  simp_rw [integral_const_mul] at hYInt
  refine ⟨hYInt,?_⟩
  calc
    _ = ∫ z in physicalPeriodBand Y Z, f (OrbitSurface.projection Γ (P • z)) := by
      rw [←hP.map_eq]
      apply integral_map hP.measurable.aemeasurable
      rw [hP.map_eq]
      exact hf.aestronglyMeasurable
    _ = ∫ z in physicalPeriodBand Y Z, W (xy z) :=
      integral_congr_ae (Eventually.of_forall (fun z=>(hPull z).symm))
    _ = ∫ p,W p ∂((volume.prod volume).restrict R).withDensity
        (fun p : ℝ×ℝ=>ENNReal.ofReal (1/p.2^2)) := hCoord.integral_comp hEmb W
    _ = ∫ p,(1/p.2^2)*W p ∂μ₁.prod μ₂ := by
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
      simp only [μ₁,μ₂,Measure.prod_restrict,ENNReal.toReal_ofReal (hNonneg _),smul_eq_mul]
      rfl
    _ = _ := by
      rw [integral_prod_symm _ hWeight]
      simp_rw [integral_const_mul]
      rfl

/-- The paper cuts its model cusp at circumference 1/4. The physical
annulus between heights 4 and 4e has the exact stated area and its actual
area-normalized integral is bounded below by the original boundary mean. -/
theorem actual_cusp_quarter_annulus_mean_le
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (P : SL(2,ℝ))
    (hFrame : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (u : ActualPDE.Surface Γ→ℂ) (k : ℝ) (hk : 0<k) (hk' : k≤1/2)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hPos : ∀ p, 0≤(u p).re) :
    let A := physicalCuspAnnulus Γ P 4 (4*Real.exp 1)
    (ActualPDE.surfaceArea Γ A).toReal = (1/4)*(1-Real.exp (-1)) ∧
    (∫ t in Ico (0:ℝ) 1, (actualLogCuspPullback Γ u P 4 (by norm_num) (0,t)).re) ≤
      (∫ p in A, (u p).re ∂ActualPDE.surfaceArea Γ)/(ActualPDE.surfaceArea Γ A).toReal := by
  dsimp only
  let Z := 4*Real.exp 1
  let A := physicalCuspAnnulus Γ P 4 Z
  have hh := Real.self_le_sinh_iff.mpr (by norm_num : (0:ℝ)≤1/4)
  have hDepth : 1/(2*Real.sinh (1/4))<4 := by
    apply (div_lt_iff₀ (by positivity : 0<2*Real.sinh (1/4))).mpr
    linarith
  obtain ⟨hA,hFin,_⟩ := physical_annulus_measure_dictionary Γ γ hγ P hFrame 4 Z hDepth
  have hFin' : ActualPDE.surfaceArea Γ A≠⊤ := hFin
  have hConst : IntegrableOn (fun _ : ActualPDE.Surface Γ=>(1:ℝ)) A (ActualPDE.surfaceArea Γ) :=
    integrableOn_const hFin'
  obtain ⟨hW,hAr⟩ := framed_annulus_integral_of_integrable Γ γ hγ P hFrame
    4 Z hDepth (by norm_num) _ hConst
  have hW' : IntegrableOn (fun y : ℝ=>1/y^2) (Icc 4 Z) := by
    simpa [MeasureTheory.measureReal_def] using hW
  have hAreal : (ActualPDE.surfaceArea Γ A).toReal=∫ y in Icc (4:ℝ) Z,1/y^2 := by
    simpa [A,MeasureTheory.measureReal_def] using hAr
  have hZ : (4:ℝ)≤Z := by unfold Z; have h := Real.one_le_exp (zero_le_one' ℝ); linarith
  have hJ : (∫ y in Icc (4:ℝ) Z,1/y^2)=(1/4)*(1-Real.exp (-1)) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hZ]
    have hI : IntervalIntegrable (fun y : ℝ=>1/y^2) volume 4 Z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hZ).2
        (hW'.mono_set Ioc_subset_Icc_self)
    have hD (y : ℝ) (hy : y∈uIcc (4:ℝ) Z) : HasDerivAt (fun y : ℝ=>-y⁻¹) (1/y^2) y := by
      rw [uIcc_of_le hZ] at hy
      have hy0 : 0<y := (by norm_num : (0:ℝ)<4).trans_le hy.1
      change HasDerivAt (-(id : ℝ→ℝ)⁻¹) (1/y^2) y
      simpa only [id_eq,neg_div,neg_neg] using (((hasDerivAt_id y).inv hy0.ne').neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI]
    have he := (Real.exp_pos 1).ne'
    unfold Z
    rw [Real.exp_neg,mul_inv_rev]
    ring
  have hArea := hAreal.trans hJ
  let h : ActualPDE.Surface Γ→ℝ := fun p=>(u p).re
  have huI : IntegrableOn u A (ActualPDE.surfaceArea Γ) :=
    (integrableOn_Lp_of_measure_ne_top (hu.1.2.toLp u) (by norm_num) hFin').congr
      (ae_restrict_of_ae hu.1.2.coeFn_toLp)
  have hI : IntegrableOn h A (ActualPDE.surfaceArea Γ) := huI.re
  obtain ⟨hF,hEq⟩ := framed_annulus_integral_of_integrable Γ γ hγ P hFrame
    4 Z hDepth (by norm_num) h hI
  have hSub : ((fun z : ℍ => P • z) '' horoballStrip 1 4) ⊆
      ((fun z : ℍ => P • z) '' horoballStrip 1 1) :=
    image_mono (fun z hz=>⟨hz.1,(by norm_num : (1:ℝ)≤4).trans_lt hz.2⟩)
  have hInj := (actual_unit_cusp_period_injective Γ P γ hγ hFrame).mono hSub
  let m := ∫ t in Ico (0:ℝ) 1, (actualLogCuspPullback Γ u P 4 (by norm_num) (0,t)).re
  have hYMean (y : ℝ) (hy : y∈Icc (4:ℝ) Z) :
      m ≤ ∫ t in Ico (0:ℝ) 1,
        h (OrbitSurface.projection Γ (P • logarithmicCuspPoint 4 (by norm_num) (Real.log (y/4),t))) := by
    have hy' : 1≤y/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by simpa using hy.1)
    simpa only [m,h,actualLogCuspPullback] using actual_log_cusp_zero_mean_le Γ u P 4
      (by norm_num) γ hFrame k hk hk' hu hInj hPos (Real.log (y/4)) (Real.log_nonneg hy')
  have hK : m*(∫ y in Icc (4:ℝ) Z,1/y^2)≤∫ p in A,h p ∂ActualPDE.surfaceArea Γ := by
    rw [←integral_const_mul,hEq]
    apply setIntegral_mono_on (hW'.const_mul m) hF measurableSet_Icc
    intro y hy
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (hYMean y hy) (by positivity)
  refine ⟨hArea,?_⟩
  have hAreaPos : 0<(ActualPDE.surfaceArea Γ A).toReal := by
    rw [hArea]
    exact mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  apply (le_div_iff₀ hAreaPos).mpr
  rwa [hAreal]

end WP.V5.Spectral.FunnelModes
