import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergRealEulerProduct
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExponentialIntegralConstant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Abelian continuation at the real simple zero of the actual oriented
Selberg product. The only endpoint inputs are its unaltered, fixed-surface
orbital heat integrability statements. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real WP.Geometry.HyperbolicModel
open WP.Geometry.ActualOrientedPrimitive WP.V5.Stage1.OrbitalGaussian
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal

/-- An integrable function on positive times keeps its integral in the
right limit of exponential damping. -/
private theorem positive_time_damping_tendsto {F : ℝ→ℝ}
    (hF : IntegrableOn F (Ioi (0:ℝ))) :
    Tendsto (fun q : ℝ => ∫ t in Ioi (0:ℝ), exp (-q*t)*F t)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (∫ t in Ioi (0:ℝ), F t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖F t‖)
  · exact Eventually.of_forall fun q => (by fun_prop : Measurable (fun t : ℝ => exp (-q*t))).aestronglyMeasurable.mul hF.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      have hq0 : 0<q := hq
      have ht0 : 0<t := ht
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq0.le) ht0.le))
  · exact hF.norm
  · apply ae_of_all
    intro t
    have h : Continuous (fun q : ℝ => exp (-q*t)*F t) := by fun_prop
    have hT := (h.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul] using hT

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ≠⊤)

/-- The scalar heat orbital statistic on the same genuine finite-area SL lift. -/
def actualOrientedOrbitalHeatReal (t : ℝ) : ℝ := (actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)).re

/-- The original J_X with its zero mode subtracted at times above one. -/
def orientedOrbitalHeatIntegral : ℝ :=
  (∫ t in Ioo (0:ℝ) 1, actualOrientedOrbitalHeatReal Γ t/t) +
    ∫ t in Ioi (1:ℝ), (actualOrientedOrbitalHeatReal Γ t-1)/t

/-- Positive-time density with precisely the paper's constant mode cut. -/
def orientedOrbitalTimeDensity (t : ℝ) : ℝ :=
  (actualOrientedOrbitalHeatReal Γ t-(Ioi (1:ℝ)).indicator (fun _=>(1:ℝ)) t)/t

theorem oriented_orbital_time_density_integral
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLarge : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ))) :
    IntegrableOn (orientedOrbitalTimeDensity Γ) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), orientedOrbitalTimeDensity Γ t) = orientedOrbitalHeatIntegral Γ := by
  let B := actualOrientedOrbitalHeatReal Γ
  let C := (Ioi (1:ℝ)).indicator (fun _=> (1:ℝ))
  let f (t : ℝ) := (B t-C t)/t
  have hEqSmall (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : f t = B t/t := by
    have h1 : t∉Ioi (1:ℝ) := not_lt_of_ge ht.2
    simp only [f,C,indicator_of_notMem h1,sub_zero]
  have hEqLarge (t : ℝ) (ht : t∈Ioi (1:ℝ)) : f t = (B t-1)/t := by
    simp only [f,C,indicator_of_mem ht]
  have hIsmall : IntegrableOn f (Ioc (0:ℝ) 1) :=
    ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).2 hSmall).congr
      ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (hEqSmall t ht).symm))
  have hIlarge : IntegrableOn f (Ioi (1:ℝ)) :=
    hLarge.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => (hEqLarge t ht).symm))
  have hUnion : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hI : IntegrableOn f (Ioi (0:ℝ)) := hUnion ▸ integrableOn_union.mpr ⟨hIsmall,hIlarge⟩
  have hJ : (∫ t in Ioi (0:ℝ), f t)=orientedOrbitalHeatIntegral Γ := by
    have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr (fun t ht ho => ho.not_ge ht.2)
    rw [←hUnion,setIntegral_union hd measurableSet_Ioi hIsmall hIlarge,
      setIntegral_congr_fun measurableSet_Ioc hEqSmall,integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioi hEqLarge]
    rfl
  exact ⟨hI,hJ⟩

include hf in
/-- Exact finite-parameter subtraction of the geometric constant mode. -/
theorem actual_oriented_selberg_log_div_identity
    (hI : IntegrableOn (orientedOrbitalTimeDensity Γ) (Ioi (0:ℝ))) (s : ℝ) (hs : 1<s) :
    let q := s*(s-1)
    log (actualOrientedSelbergEulerReal Γ s/q) =
      -((∫ t in Ioi (0:ℝ), exp (-q*t)*orientedOrbitalTimeDensity Γ t) +
        ((∫ t in Ioi (1:ℝ), exp (-q*t)/t)+log q)) := by
  let B := actualOrientedOrbitalHeatReal Γ
  let C := (Ioi (1:ℝ)).indicator (fun _=> (1:ℝ))
  let f (t : ℝ) := (B t-C t)/t
  let D (q : ℝ) := ∫ t in Ioi (0:ℝ), exp (-q*t)*f t
  let E (q : ℝ) := (∫ t in Ioi (1:ℝ), exp (-q*t)/t)+log q
  let q (s : ℝ) := s*(s-1)
  change IntegrableOn f (Ioi (0:ℝ)) at hI
  change log (actualOrientedSelbergEulerReal Γ s/q s)=-(D (q s)+E (q s))
  have hs' : 1<s := hs
  have hqs : 0<q s := mul_pos (zero_lt_one.trans hs') (sub_pos.mpr hs')
  obtain ⟨hEuler,hBI,hM⟩ := actual_full_orbital_heat_mellin_euler Γ hf s hs'
  have hgMeas : Measurable (fun t : ℝ => exp (-q s*t)) := by fun_prop
  have hDInt : IntegrableOn (fun t => exp (-q s*t)*f t) (Ioi (0:ℝ)) := by
    refine hI.norm.mono' (hgMeas.aestronglyMeasurable.mul hI.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_))
    rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
    have ht0 : 0<t := ht
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hqs.le) ht0.le))
  let K (t : ℝ) := C t*(exp (-q s*t)/t)
  have hBI' : IntegrableOn (fun t => exp (-q s*t)*B t/t) (Ioi (0:ℝ)) := hBI
  have hKint : IntegrableOn K (Ioi (0:ℝ)) := by
    refine (hBI'.sub hDInt).congr (ae_of_all _ (fun t => ?_))
    dsimp [K,f]
    ring
  have hKI : (∫ t in Ioi (0:ℝ), K t) = ∫ t in Ioi (1:ℝ), exp (-q s*t)/t := by
    have he : K = (Ioi (1:ℝ)).indicator (fun t => exp (-q s*t)/t) := by
      funext t
      by_cases ht : t∈Ioi (1:ℝ) <;> simp [K,C,ht]
    rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
  have hAll : (∫ t in Ioi (0:ℝ), exp (-q s*t)*B t/t) = D (q s)+(∫ t in Ioi (1:ℝ), exp (-q s*t)/t) := by
    rw [←hKI,←integral_add hDInt hKint]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp [f,K]; ring
  have hM' : (∫ t in Ioi (0:ℝ), exp (-q s*t)*B t/t) = -log (actualOrientedSelbergEulerReal Γ s) := hM
  rw [log_div hEuler.ne' hqs.ne']
  unfold E
  linarith [hM',hAll]

include hf in
/-- The original right quotient at s=1 has a strict positive limit with
the exact Euler constant and the same literal time integrals as the paper. -/
theorem actual_oriented_euler_right_derivative
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLarge : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ))) :
    Tendsto (fun s : ℝ => actualOrientedSelbergEulerReal Γ s/(s-1))
      (𝓝[Ioi (1:ℝ)] 1) (𝓝 (exp (Real.eulerMascheroniConstant-orientedOrbitalHeatIntegral Γ))) := by
  let B := actualOrientedOrbitalHeatReal Γ
  let C := (Ioi (1:ℝ)).indicator (fun _=> (1:ℝ))
  let f (t : ℝ) := (B t-C t)/t
  let J := orientedOrbitalHeatIntegral Γ
  obtain ⟨hI,hJ⟩ := oriented_orbital_time_density_integral Γ hSmall hLarge
  change IntegrableOn f (Ioi (0:ℝ)) at hI
  change (∫ t in Ioi (0:ℝ), f t)=J at hJ
  let D (q : ℝ) := ∫ t in Ioi (0:ℝ), exp (-q*t)*f t
  let E (q : ℝ) := (∫ t in Ioi (1:ℝ), exp (-q*t)/t)+log q
  let q (s : ℝ) := s*(s-1)
  have hD : Tendsto D (𝓝[Ioi (0:ℝ)] 0) (𝓝 J) := by rw [←hJ]; exact positive_time_damping_tendsto hI
  have hE : Tendsto E (𝓝[Ioi (0:ℝ)] 0) (𝓝 (-Real.eulerMascheroniConstant)) :=
    selberg_exponential_integral_euler_limit
  have hq : Tendsto q (𝓝[Ioi (1:ℝ)] 1) (𝓝[Ioi (0:ℝ)] 0) := by
    have hC : Continuous q := by dsimp [q]; fun_prop
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have ht := (hC.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
      simpa only [q,sub_self,mul_zero] using ht
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 1<s := hs
      exact mul_pos (zero_lt_one.trans hs') (sub_pos.mpr hs')
  have hEq (s : ℝ) (hs : s∈Ioi (1:ℝ)) :
      log (actualOrientedSelbergEulerReal Γ s/q s)=-(D (q s)+E (q s)) :=
    actual_oriented_selberg_log_div_identity Γ hf hI s hs
  have hLog : Tendsto (fun s => log (actualOrientedSelbergEulerReal Γ s/q s))
      (𝓝[Ioi (1:ℝ)] 1) (𝓝 (Real.eulerMascheroniConstant-J)) := by
    have h : -(J + -Real.eulerMascheroniConstant) = Real.eulerMascheroniConstant-J := by ring
    rw [←h]
    refine (((hD.comp hq).add (hE.comp hq)).neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hEq s hs).symm
  have hDiv : Tendsto (fun s => actualOrientedSelbergEulerReal Γ s/q s)
      (𝓝[Ioi (1:ℝ)] 1) (𝓝 (exp (Real.eulerMascheroniConstant-J))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hLog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1<s := hs
    exact Real.exp_log (div_pos (actual_full_orbital_heat_mellin_euler Γ hf s hs').1
      (mul_pos (zero_lt_one.trans hs') (sub_pos.mpr hs')))
  have hS : Tendsto (fun s : ℝ => s) (𝓝[Ioi (1:ℝ)] 1) (𝓝 1) := nhdsWithin_le_nhds
  have h := hS.mul hDiv
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1<s := hs
  dsimp [q]
  field_simp [(zero_lt_one.trans hs').ne']

include hf in
/-- Any differentiable continuation of the original oriented product
with its prescribed zero has positive derivative and exactly (V.16). -/
theorem actual_oriented_selberg_derivative_log
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLarge : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ)))
    (Z : ℝ→ℝ) (hZ : DifferentiableAt ℝ Z 1) (hZ0 : Z 1=0)
    (hEuler : ∀ s : ℝ, 1<s → Z s=actualOrientedSelbergEulerReal Γ s) :
    0<deriv Z 1 ∧ log (deriv Z 1) = Real.eulerMascheroniConstant-orientedOrbitalHeatIntegral Γ := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by exact lt_irrefl (1:ℝ))).mp
    (hZ.hasDerivAt.hasDerivWithinAt (s:=Ioi (1:ℝ)))
  have hT := actual_oriented_euler_right_derivative Γ hf hSmall hLarge
  have hSlope : Tendsto (fun s => actualOrientedSelbergEulerReal Γ s/(s-1))
      (𝓝[Ioi (1:ℝ)] 1) (𝓝 (deriv Z 1)) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field,hZ0,sub_zero,hEuler s hs]
  have he := tendsto_nhds_unique hSlope hT
  rw [he,Real.log_exp]
  exact ⟨Real.exp_pos _,rfl⟩


include hf in
/-- The preceding real limit identifies the actual complex Selberg
derivative as soon as its continuation agrees with the oriented product.
Its complex value is the stated positive real scalar. -/
theorem actual_oriented_selberg_complex_derivative
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLarge : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ)))
    (Z : ℂ→ℂ) (hZ : DifferentiableAt ℂ Z 1) (hZ0 : Z 1=0)
    (hEuler : ∀ s : ℝ, 1<s → Z (s:ℂ)=(actualOrientedSelbergEulerReal Γ s:ℂ)) :
    deriv Z 1 = ((exp (Real.eulerMascheroniConstant-orientedOrbitalHeatIntegral Γ):ℝ):ℂ) := by
  have hEmbed : Tendsto ((↑) : ℝ→ℂ) (𝓝[Ioi (1:ℝ)] 1) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h := (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
      simpa only [Complex.ofReal_one] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 1<s := hs
      change (s:ℂ) ≠ 1
      rw [←Complex.ofReal_one,Ne,Complex.ofReal_inj]
      exact hs'.ne'
  have hR := actual_oriented_euler_right_derivative Γ hf hSmall hLarge
  have hR' : Tendsto (fun s : ℝ => ((actualOrientedSelbergEulerReal Γ s/(s-1):ℝ):ℂ))
      (𝓝[Ioi (1:ℝ)] 1)
      (𝓝 ((exp (Real.eulerMascheroniConstant-orientedOrbitalHeatIntegral Γ):ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  have hSlope := hZ.hasDerivAt.tendsto_slope.comp hEmbed
  apply tendsto_nhds_unique _ hR'
  apply hSlope.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change slope Z 1 (s:ℂ) = ((actualOrientedSelbergEulerReal Γ s/(s-1):ℝ):ℂ)
  rw [slope_def_field,hZ0,sub_zero,hEuler s hs,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]

end WP.V5.Stage1.RegularizedHeat
