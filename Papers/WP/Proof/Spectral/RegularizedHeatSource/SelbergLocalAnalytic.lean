import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergDerivativeAbelian
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExponentialIntegralRegular
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExponentialIntegralAnalytic
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveTimeLaplace

/-! Canonical actual Selberg germ at the simple zero. The real Euler
product, the heat trace, and this germ all use the original orientations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real WP.Geometry.HyperbolicModel
open WP.Geometry.ActualOrientedPrimitive WP.V5.Stage1.OrbitalGaussian
open WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ≠⊤)

/-- The actual local holomorphic continuation through the Selberg zero.
The time density and the endpoint subtraction are precisely the paper's. -/
def actualOrientedSelbergLocalAnalytic (s : ℂ) : ℂ :=
  let q := s*(s-1)
  q*Complex.exp ((Real.eulerMascheroniConstant:ℂ)-
    positiveTimeSignedLaplace (orientedOrbitalTimeDensity Γ) q-expIntegralRegularComplex q)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem oriented_orbital_time_density_exponential_integrable (δ : ℝ) (hδ : 0<δ)
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLarge : IntegrableOn (fun t => exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    IntegrableOn (fun t => exp (δ*t)*|orientedOrbitalTimeDensity Γ t|) (Ioi (0:ℝ)) := by
  let B := actualOrientedOrbitalHeatReal Γ
  let F := orientedOrbitalTimeDensity Γ
  have hI : IntegrableOn (fun t=>B t/t) (Ioc (0:ℝ) 1) :=
    ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).2 hSmall)
  have hSub : ∀ t∈Ioc (0:ℝ) 1, F t=B t/t := by
    intro t ht
    have h : t∉Ioi (1:ℝ) := not_lt_of_ge ht.2
    simp only [F,B,orientedOrbitalTimeDensity,indicator_of_notMem h,sub_zero]
  have hNear : IntegrableOn (fun t=>exp (δ*t)*|B t/t|) (Ioc (0:ℝ) 1) := by
    have hExp : Measurable (fun t : ℝ=>exp (δ*t)) := by fun_prop
    refine (hI.abs.const_mul (exp δ)).mono' (hExp.aestronglyMeasurable.mul hI.abs.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hδ.le])) (abs_nonneg _)
  have hSmall' : IntegrableOn (fun t=>exp (δ*t)*|F t|) (Ioc (0:ℝ) 1) :=
    hNear.congr ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => by
      change exp (δ*t)*|B t/t| = exp (δ*t)*|F t|
      rw [hSub t ht]))
  have hLarge' : IntegrableOn (fun t=>exp (δ*t)*|F t|) (Ioi (1:ℝ)) :=
    hLarge.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
      simp only [F,orientedOrbitalTimeDensity,indicator_of_mem ht]))
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  exact ⟨hSmall',hLarge'⟩

include hf in
private theorem oriented_orbital_large_integrable (δ : ℝ) (hδ : 0<δ)
    (hLarge : IntegrableOn (fun t => exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ)) := by
  let f (t : ℝ) := (actualOrientedOrbitalHeatReal Γ t-1)/t
  have hM : AEStronglyMeasurable f ((volume:Measure ℝ).restrict (Ioi 1)) := by
    have hCont : ContinuousOn f (Ioi (1:ℝ)) := by
      let B := actualOrientedOrbitalHeatReal Γ
      have hMap : MapsTo ((↑) : ℝ→ℂ) (Ioi (1:ℝ)) {z : ℂ | 0<z.re} := by
        intro t ht
        change 1<t at ht
        simpa only [mem_ofPred_eq,Complex.ofReal_re] using (zero_lt_one.trans ht)
      have h := ((actual_full_orbital_heat_analyticOnNhd Γ hf).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hMap)
      change ContinuousOn (fun t => (B t-1)/t) (Ioi (1:ℝ))
      exact ((Complex.continuous_re.comp_continuousOn h).sub continuousOn_const).div
        continuousOn_id (fun t ht => (zero_lt_one.trans (show 1<t from ht)).ne')
    exact hCont.aestronglyMeasurable measurableSet_Ioi
  refine hLarge.mono' hM ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg hδ.le ht0.le))

include hf in
/-- The canonical actual complex germ is analytic at one, agrees near
one with the original oriented Euler product, and has its exact positive
simple-zero derivative. No continuation hypothesis is needed. -/
theorem actual_oriented_selberg_local_germ
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hExp : ∃ δ : ℝ, 0<δ ∧
      IntegrableOn (fun t=>exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    AnalyticAt ℂ (actualOrientedSelbergLocalAnalytic Γ) 1 ∧
      actualOrientedSelbergLocalAnalytic Γ 1=0 ∧
      HasDerivAt (actualOrientedSelbergLocalAnalytic Γ)
        (Complex.ofReal (exp (Real.eulerMascheroniConstant-orientedOrbitalHeatIntegral Γ))) 1 ∧
      ∀ᶠ s : ℝ in 𝓝[Ioi (1:ℝ)] 1,
        actualOrientedSelbergLocalAnalytic Γ (s:ℂ)=(actualOrientedSelbergEulerReal Γ s:ℂ) := by
  obtain ⟨δ,hδ,hLargeExp⟩ := hExp
  let F := orientedOrbitalTimeDensity Γ
  have hLarge := oriented_orbital_large_integrable Γ hf δ hδ hLargeExp
  obtain ⟨hFI,hJ⟩ := oriented_orbital_time_density_integral Γ hSmall hLarge
  have hMoment := oriented_orbital_time_density_exponential_integrable Γ δ hδ hSmall hLargeExp
  let q (s : ℂ) := s*(s-1)
  let γ : ℝ := Real.eulerMascheroniConstant
  let Ψ (s : ℂ) := (γ:ℂ)-positiveTimeSignedLaplace F (q s)-expIntegralRegularComplex (q s)
  have hq1 : q 1=0 := by simp [q]
  have hqA : AnalyticAt ℂ q 1 := analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
  have hLap : AnalyticAt ℂ (positiveTimeSignedLaplace F) (q 1) := by
    rw [hq1]
    exact positive_time_signed_laplace_analyticAt F hFI δ hδ hMoment
  have hΨ : AnalyticAt ℂ Ψ 1 := (analyticAt_const.sub (hLap.comp hqA)).sub
    ((expIntegralRegularComplex_analyticAt (q 1)).comp hqA)
  have hExpA : AnalyticAt ℂ (fun s=>Complex.exp (Ψ s)) 1 := hΨ.cexp
  have hΨ1 : Ψ 1=Complex.ofReal (γ-orientedOrbitalHeatIntegral Γ) := by
    unfold Ψ
    rw [hq1,expIntegralRegularComplex_zero,sub_zero,←Complex.ofReal_zero,
      positive_time_signed_laplace_ofReal F hFI δ hδ hMoment 0 le_rfl]
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,F,hJ,Complex.ofReal_sub]
  have hqd : HasDerivAt q 1 1 := by
    have h := (hasDerivAt_id (1:ℂ)).mul ((hasDerivAt_id (1:ℂ)).sub_const 1)
    change HasDerivAt (id * fun x : ℂ=>x-1) 1 1
    simpa only [id_eq,sub_self,one_mul,mul_zero,zero_add] using h
  refine ⟨hqA.mul hExpA,by simp [actualOrientedSelbergLocalAnalytic],?_,?_⟩
  · have h := hqd.mul hExpA.differentiableAt.hasDerivAt
    change HasDerivAt (q * fun s=>Complex.exp (Ψ s)) _ 1
    have hE : Complex.exp (Ψ 1)=Complex.ofReal (exp (γ-orientedOrbitalHeatIntegral Γ)) := by
      rw [hΨ1,Complex.ofReal_exp]
    simpa only [hq1,hE,one_mul,zero_mul,add_zero] using h
  · have hC : Continuous (fun s : ℝ => s*(s-1)) := by fun_prop
    have hT : Tendsto (fun s : ℝ => s*(s-1)) (𝓝 (1:ℝ)) (𝓝 0) := by
      simpa only [sub_self,mul_zero] using (hC.continuousAt (x:=(1:ℝ))).tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hT (Iic_mem_nhds (show (0:ℝ)<1 by norm_num)))]
      with s hs hs1
    have hs' : 1<s := hs
    let r := s*(s-1)
    have hr : 0<r := mul_pos (zero_lt_one.trans hs') (sub_pos.mpr hs')
    have hq': q (s:ℂ)=Complex.ofReal r := by unfold q r; push_cast; ring
    have hE := exponential_integral_regular_part r hr hs1
    have hLog := actual_oriented_selberg_log_div_identity Γ hf hFI s hs'
    have hPos := (actual_full_orbital_heat_mellin_euler Γ hf s hs').1
    change q (s:ℂ)*Complex.exp (Ψ (s:ℂ)) = _
    unfold Ψ
    rw [hq',positive_time_signed_laplace_ofReal F hFI δ hδ hMoment r hr.le,
      expIntegralRegularComplex_ofReal r hr,←Complex.ofReal_sub,←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have he : γ-(∫ t in Ioi (0:ℝ), exp (-r*t)*F t)-(∫ t in (0:ℝ)..1, (1-exp (-r*t))/t) =
        log (actualOrientedSelbergEulerReal Γ s/r) := by
      change log (actualOrientedSelbergEulerReal Γ s/r) =
        -((∫ t in Ioi (0:ℝ), exp (-r*t)*F t)+((∫ t in Ioi (1:ℝ), exp (-r*t)/t)+log r)) at hLog
      unfold γ
      linarith [hE,hLog]
    rw [he,Real.exp_log (div_pos hPos hr)]
    field_simp

end WP.V5.Stage1.RegularizedHeat
