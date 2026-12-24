import Papers.WP.Proof.Spectral.EisensteinResidue.RadialForcePairing
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingCuspGraph

/-! Pairing with the original compact cusp force uses the actual physical
period-one measure and the one-dimensional outgoing constant mode. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Spectral.FunnelModes

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

private theorem native_tail_projection_strip (j : Fin C.count) :
    range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j)) =
      OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 (C.height j)) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    let z := Cusps.upperPoint q.val.1 ⟨q.val.2,(C.height_pos j).trans q.property.2⟩
    refine ⟨C.scaling j • z,⟨z,?_,rfl⟩,rfl⟩
    change z.re∈Ico (0:ℝ) 1 ∧ C.height j<z.im
    simpa [z,Cusps.upperPoint] using q.property
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨⟨(z.re,z.im),⟨hz.1,hz.2⟩⟩,?_⟩
    have he : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩=z := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [Cusps.upperPoint]
    change OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩) = _
    rw [he]

/-- An original cutoff force paired with a continuous graph representative
is the integral of the actual angular mean against its physical band defect. -/
theorem original_physical_cusp_force_inner_band_mean
    (j : Fin C.count) (σ : ℂ) {T : ℝ} (hNativeT : C.height j<T)
    (w F : V) (u : Q→ℂ) (hu : Continuous u) (huAe : u=ᵐ[μ] (w : Q→ℂ))
    (hF : (F : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j σ T)
    (m : ℝ→ℂ)
    (hMean : ∀ (y : ℝ) (hy : y∈Icc T (T+1)),
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t
        ⟨y,(C.height_pos j).trans (hNativeT.trans_le hy.1)⟩))=m y) :
    ⟪w,F⟫_ℂ=∫ y in Icc T (T+1),
      conj (m y)*incomingCuspRadialDefect σ T y*((1/y^2:ℝ):ℂ) := by
  let a := C.height j
  have ha : 0<a := C.height_pos j
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul (C.scaling j)
  let Y := horoballStrip 1 a
  let B := OrbitSurface.projection Γ '' (e '' Y)
  let f := explicitActualCuspForce Γ C j σ T
  let d := incomingCuspRadialDefect σ T
  let g (p : Q) := conj (u p)*f p
  have h0 (y : ℝ) (hy : y≤(a+T)/2) : d y=0 := by
    have h := incomingCuspDefect_coefficients_zero_outside (T := T) (y := y)
      (fun hI => (not_le_of_gt (show y<T by linarith [show a<T from hNativeT])) hI.1)
    simp [d,incomingCuspRadialDefect,h.1,h.2]
  have hMid : C.height j<(a+T)/2 := by change a<(a+T)/2; linarith [show a<T from hNativeT]
  have hdCont : Continuous d := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y=0
    · subst y
      have he : d =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds (show 0<(a+T)/2 by linarith [show a<T from hNativeT])] with x hx
        exact h0 x hx.le
      exact continuousAt_const.congr he.symm
    · unfold d incomingCuspRadialDefect complexLogHeightWave
      exact (((incomingCuspDefectConstant_continuous T).continuousAt).add
        (continuousAt_const.mul (incomingCuspDefectLinear_continuous T).continuousAt)).mul
          (Complex.continuous_exp.continuousAt.comp ((continuousAt_const).mul
            (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log h))))
  have hfCont : Continuous f := by
    apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
    simp only [Function.comp_def,f,explicitActualCuspForce,cuspProfile_projection]
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases cuspProfileUpstairs_eventually_zero_or_single Γ C j d hMid h0 z with h|⟨q,_,h⟩
    · exact continuousAt_const.congr h.symm
    · have hHeight := UpperHalfPlane.continuous_im.comp ((isometry_smul ℍ (C.scaling j)⁻¹).continuous.comp
        (isometry_smul ℍ ((q.out : Γ) : SL(2,ℝ))).continuous)
      exact (hdCont.comp hHeight).continuousAt.congr h.symm
  have hfMeas := hfCont.measurable
  have hAe : (fun p : Q => ⟪w p,F p⟫_ℂ)=ᵐ[μ] g := by
    filter_upwards [huAe,hF] with p hp hf
    simp only [RCLike.inner_apply,g,←hp,hf,mul_comm,f]
  have hg : Integrable g μ := (MeasureTheory.L2.integrable_inner w F).congr hAe
  have hgSupp (p : Q) (hp : p∉B) : g p=0 := by
    have h := cuspProfile_zero_of_outside_native_tail Γ C j d hMid h0 p (by
      rw [native_tail_projection_strip Γ C j]; exact hp)
    change conj (u p)*cuspProfile Γ C j d p=0
    rw [h,mul_zero]
  have hgMeas : Measurable g := (Complex.continuous_conj.comp hu).measurable.mul hfMeas
  let μx := (volume : Measure ℝ).restrict (Ico 0 1)
  let μy := (volume : Measure ℝ).restrict (Ioi a)
  let R (p : ℝ×ℝ) := ENNReal.ofReal (1/p.2^2)
  let Z (p : ℝ×ℝ) : ℍ := ⟨⟨p.1,max p.2 a⟩,ha.trans_le (le_max_right _ _)⟩
  let U (p : ℝ×ℝ) := g (OrbitSurface.projection Γ (e (Z p)))
  let coord (z : ℍ) := (z.re,z.im)
  have hY : MeasurableSet Y := measurableSet_horoballStrip _ _
  have hS : MeasurableSet (e '' Y) := e.measurableEmbedding.measurableSet_image.mpr hY
  have hinj : InjOn (OrbitSurface.projection Γ) (e '' Y) := original_atlas_strip_injOn Γ C j le_rfl
  have he₀ : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (C.scaling j)) volume
  have he : MeasurePreserving e (volume.restrict Y) (volume.restrict (e '' Y)) := by
    refine ⟨e.measurable,?_⟩
    have h := e.measurableEmbedding.restrict_map (volume : Measure ℍ) (e '' Y)
    rw [he₀.map_eq,Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  have hP := (OrbitSurface.measurePreserving_projection_area_restrict Γ hS hinj).comp he
  have hc := original_unit_strip_height_measurePreserving a ha
  have hZ : Continuous Z := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk (continuous_snd.max continuous_const)))
  have hU : Measurable U := hgMeas.comp ((OrbitSurface.measurable_projection Γ).comp
    (e.measurable.comp hZ.measurable))
  have hEq (z : ℍ) (hz : z∈Y) : U (coord z)=g ((OrbitSurface.projection Γ ∘ e) z) := by
    have h : Z (coord z)=z := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · exact max_eq_left hz.2.le
    simp only [U,h,Function.comp_apply]
  have hInt : IntegrableOn (U ∘ coord) Y := by
    have hJ : IntegrableOn (g ∘ (OrbitSurface.projection Γ ∘ e)) Y :=
      hP.integrable_comp_of_integrable hg.integrableOn
    exact hJ.congr_fun (fun z hz => (hEq z hz).symm) hY
  have hUd : Integrable U ((μx.prod μy).withDensity R) := (hc.integrable_comp hU.aestronglyMeasurable).mp hInt
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hNonneg (p : ℝ×ℝ) : 0≤1/p.2^2 := by positivity
  have hUw : Integrable (fun p : ℝ×ℝ => (1/p.2^2) • U p) (μx.prod μy) := by
    simpa only [R,ENNReal.toReal_ofReal (hNonneg _)] using
      (integrable_withDensity_iff_integrable_smul' hR (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hUd
  have hNative : (∫ p,g p ∂μ)=∫ y in Ioi a,(1/y^2) • ∫ t,U (t,y) ∂μx := by
    calc
      _ = ∫ p in B,g p ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hgSupp).symm
      _ = ∫ z in Y,g ((OrbitSurface.projection Γ ∘ e) z) := by
        rw [←hP.map_eq]
        apply integral_map hP.measurable.aemeasurable
        rw [hP.map_eq]
        exact hg.integrableOn.aestronglyMeasurable
      _ = ∫ z in Y,U (coord z) := (setIntegral_congr_fun hY hEq).symm
      _ = ∫ p,U p ∂(μx.prod μy).withDensity R := by
        rw [←hc.map_eq,integral_map hc.measurable.aemeasurable hU.aestronglyMeasurable]
      _ = ∫ p,(1/p.2^2) • U p ∂μx.prod μy := by
        rw [integral_withDensity_eq_integral_toReal_smul hR
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [R,ENNReal.toReal_ofReal (hNonneg _)]
      _ = _ := by
        rw [←integral_prod_swap]
        change (∫ z, (((fun p : ℝ×ℝ => (1/p.2^2) • U p) ∘ Prod.swap) z) ∂μy.prod μx)=_
        rw [integral_prod _ hUw.swap]
        simp_rw [Function.comp_apply,Prod.swap_prod_mk,integral_smul]
        rfl
  have hAt (y : ℝ) (hy : a<y) :
      (1/y^2) • (∫ t,U (t,y) ∂μx) = conj (m y)*d y*((1/y^2:ℝ):ℂ) := by
    let yy : {y : ℝ // 0<y} := ⟨y,ha.trans hy⟩
    have hPt (t : ℝ) : U (t,y) = conj (u (Cusps.horocyclePoint Γ (C.scaling j) t yy)) * d y := by
      have h : Z (t,y)=Cusps.upperPoint t yy := by
        apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [Z,yy,Cusps.upperPoint,max_eq_left hy.le]
      change g (OrbitSurface.projection Γ (e (Z (t,y)))) = _
      rw [h]
      change conj (u (Cusps.horocyclePoint Γ (C.scaling j) t yy))*
        cuspProfile Γ C j d (Cusps.horocyclePoint Γ (C.scaling j) t yy) = _
      rw [cuspProfile_deep_horocycle Γ C j d hMid h0 t yy hy]
    simp_rw [hPt]
    by_cases hBand : y∈Icc T (T+1)
    · rw [integral_mul_const,integral_conj,show μx=volume.restrict (Icc (0:ℝ) 1) from
        restrict_Ico_eq_restrict_Icc,show yy=⟨y,(C.height_pos j).trans (hNativeT.trans_le hBand.1)⟩ from rfl,
        hMean y hBand,Complex.real_smul]
      ring
    · obtain ⟨h₁,h₂⟩ := incomingCuspDefect_coefficients_zero_outside hBand
      simp [d,incomingCuspRadialDefect,h₁,h₂]
  have hZero (y : ℝ) (hy : y∉Icc T (T+1)) : d y=0 := by
    obtain ⟨h₁,h₂⟩ := incomingCuspDefect_coefficients_zero_outside hy
    simp [d,incomingCuspRadialDefect,h₁,h₂]
  rw [MeasureTheory.L2.inner_def,integral_congr_ae hAe,hNative]
  calc
    _ = ∫ y in Ioi a, conj (m y)*d y*((1/y^2:ℝ):ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi hAt
    _ = ∫ y in Icc T (T+1), conj (m y)*d y*((1/y^2:ℝ):ℂ) := by
      symm
      rw [←Measure.restrict_restrict_of_subset (show Icc T (T+1)⊆Ioi a from
        fun y hy => lt_of_lt_of_le hNativeT hy.1)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [hZero y hy]

/-- The exact original compact forcing, paired against an actual continuous
vector with outgoing constant mode, gives the physical Green scalar. -/
theorem original_complex_physical_cusp_force_inner
    (j : Fin C.count) (σ : ℂ) {T₀ T : ℝ}
    (hT₀ : C.height j≤T₀) (hT : T₀<T)
    (w F : V) (u : Q→ℂ) (hu : Continuous u) (huAe : u=ᵐ[μ] (w : Q→ℂ))
    (hF : (F : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j σ T) (r : ℂ)
    (hMean : ∀ (y : ℝ) (hy : T₀<y),
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t ⟨y,(C.height_pos j).trans (hT₀.trans_lt hy)⟩)) =
        r*(y:ℂ)^(1-conj σ)) :
    ⟪w,F⟫_ℂ= -(2*σ-1) * conj r := by
  let a := C.height j
  have hNativeT : a<T := hT₀.trans_lt hT
  have hMid : a<(a+T)/2 := by linarith
  let d := incomingCuspRadialDefect σ T
  have hMean' (y : ℝ) (hy : y∈Icc T (T+1)) :
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t
        ⟨y,(C.height_pos j).trans (hNativeT.trans_le hy.1)⟩))=
        r*(y:ℂ)^(1-conj σ) := hMean y (hT.trans_le hy.1)
  rw [original_physical_cusp_force_inner_band_mean Γ C j σ hNativeT w F u hu huAe hF _ hMean']
  simp only [map_mul]
  have hZero (y : ℝ) (hy : y∉Icc T (T+1)) : d y=0 := by
    obtain ⟨h₁,h₂⟩ := incomingCuspDefect_coefficients_zero_outside hy
    simp [d,incomingCuspRadialDefect,h₁,h₂]
  calc
    _ = ∫ y in Ioc ((a+T)/2) (T+2),
        (conj r*conj ((y:ℂ)^(1-conj σ)))*d y*((1/y^2:ℝ):ℂ) := by
      rw [←Measure.restrict_restrict_of_subset (show Icc T (T+1)⊆Ioc ((a+T)/2) (T+2) from
        fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [show incomingCuspRadialDefect σ T y=0 from hZero y hy]
    _ = _ := by
      rw [←intervalIntegral.integral_of_le (show (a+T)/2≤T+2 by linarith)]
      have he (y : ℝ) : (conj r*conj ((y:ℂ)^(1-conj σ)))*d y*((1/y^2:ℝ):ℂ) =
          conj r*(conj ((y:ℂ)^(1-conj σ))*d y*((1/y^2:ℝ):ℂ)) := by ring
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul,
        original_complex_radial_force_pairing σ T ((a+T)/2) (T+2)
          (by linarith [C.height_pos j]) (by linarith) (by linarith)]
      ring

/-- Real specialization used by the original residue Gram pairings. -/
theorem original_physical_cusp_force_inner
    (j : Fin C.count) (σ : ℝ) {T : ℝ} (hT : C.height j<T)
    (w F : V) (u : Q→ℂ) (hu : Continuous u) (huAe : u=ᵐ[μ] (w : Q→ℂ))
    (hF : (F : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j (σ:ℂ) T) (r : ℂ)
    (hMean : ∀ (y : ℝ) (hy : C.height j<y),
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t ⟨y,(C.height_pos j).trans hy⟩)) =
        r*(y:ℂ)^(1-(σ:ℂ))) :
    ⟪w,F⟫_ℂ= -((2*σ-1 : ℝ) : ℂ) * conj r := by
  simpa only [Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_one] using original_complex_physical_cusp_force_inner Γ C j (σ:ℂ)
      le_rfl hT w F u hu huAe hF r (fun y hy => by simpa only [Complex.conj_ofReal] using hMean y hy)

#print axioms original_physical_cusp_force_inner

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
