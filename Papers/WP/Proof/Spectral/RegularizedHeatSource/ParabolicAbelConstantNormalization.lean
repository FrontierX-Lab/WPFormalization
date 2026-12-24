import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelAngleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! The unweighted physical parabolic Abel transform has its exact
central value normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Spectral.ActualTraceDeterministic

/-- The signed original Abel integral with its period-one angle kernel. -/
theorem original_parabolic_abel_unweighted_fubini
    (d : ℝ→ℝ) (hd : Measurable d) (hi : IntegrableOn d (Ioi 0) volume) :
    let A (r : ℝ) := (-(1/(√2*Real.pi))*(∫ u in Ioi r,d u/√(Real.cosh u-Real.cosh r)))*Real.cosh (r/2)
    IntegrableOn A (Ioi 0) volume ∧
      2*(∫ r in Ioi (0:ℝ),A r)=-(∫ u in Ioi (0:ℝ),d u) := by
  intro A
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let J (r u : ℝ) := Real.cosh (r/2)/√(Real.cosh u-Real.cosh r)
  let F (r u : ℝ) := (Ioi r).indicator (fun z => d z*J r z) u
  let k : ℝ := -(1/(√2*Real.pi))
  let e : ℝ := Real.pi/√2
  have hJ : Measurable (Function.uncurry J) := by
    dsimp [Function.uncurry,J]
    have hN : Continuous (fun p : ℝ×ℝ => Real.cosh (p.1/2)) := by fun_prop
    exact hN.measurable.div (by apply Continuous.measurable; fun_prop)
  have hF : Measurable (Function.uncurry F) := by
    rw [show Function.uncurry F={p : ℝ×ℝ | p.1<p.2}.indicator
      (fun p => d p.2*J p.1 p.2) by
      funext p
      rcases p with ⟨r,u⟩
      by_cases h : r<u <;> simp [Function.uncurry,F,h] ]
    exact ((hd.comp measurable_snd).mul hJ).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hSl (u : ℝ) : (fun r => F r u)=(Iio u).indicator (fun r => d u*J r u) := by
    funext r
    by_cases h : r<u <;> simp [F,h]
  have hR (u : ℝ) : μ.restrict (Iio u)=(volume : Measure ℝ).restrict (Ioo 0 u) := by
    rw [show μ=volume.restrict (Ioi (0:ℝ)) from rfl,Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext r
    simp [and_comm]
  have hRead (u : ℝ) (hu : 0<u) :
      Integrable (fun r => F r u) μ ∧
        (∫ r,F r u ∂μ)=d u*e ∧ (∫ r,‖F r u‖ ∂μ)=‖d u‖*e := by
    obtain ⟨hAng,hEq⟩ := abel_angle_integral u hu
    have hAng' : Integrable (fun r => J r u) (volume.restrict (Ioo (0:ℝ) u)) := hAng
    have hEq' : (∫ r in Ioo (0:ℝ) u,J r u)=e := hEq
    refine ⟨?_,?_,?_⟩
    · rw [hSl u,integrable_indicator_iff measurableSet_Iio]
      change Integrable _ (μ.restrict (Iio u))
      rw [hR u]
      exact hAng'.const_mul _
    · rw [hSl u,integral_indicator measurableSet_Iio,hR u,integral_const_mul,hEq']
    · have hNorm : (fun r => ‖F r u‖)=(Iio u).indicator (fun r => ‖d u‖*J r u) := by
        funext r
        by_cases h : r<u
        · have hNonneg : 0≤J r u := div_nonneg (Real.cosh_pos _).le (Real.sqrt_nonneg _)
          simp [F,h,norm_mul,Real.norm_of_nonneg hNonneg]
        · simp [F,h]
      rw [hNorm,integral_indicator measurableSet_Iio,hR u,integral_const_mul,hEq']
  have hI : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hRead u hu).1
    · apply (hi.norm.mul_const e).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hRead u hu).2.2.symm
  have hA (r : ℝ) (hr : 0<r) : A r=k*(∫ u,F r u ∂μ) := by
    have hs : μ.restrict (Ioi r)=(volume : Measure ℝ).restrict (Ioi r) := by
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
    unfold F
    rw [integral_indicator measurableSet_Ioi,hs]
    have hFactor (u : ℝ) :
        d u*J r u=Real.cosh (r/2)*(d u/√(Real.cosh u-Real.cosh r)) := by
      dsimp [J]
      ring
    simp_rw [hFactor,integral_const_mul]
    dsimp only [A,k]
    ring
  have hAe : A=ᵐ[μ] fun r => k*(∫ u,F r u ∂μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hA r hr
  refine ⟨(hI.integral_prod_left.const_mul k).congr hAe.symm,?_⟩
  rw [integral_congr_ae hAe,integral_const_mul,integral_integral_swap hI]
  have hSwap : (∫ u,∫ r,F r u ∂μ ∂μ)=(∫ u,d u ∂μ)*e := by
    rw [←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hRead u hu).2.1
  rw [hSwap]
  have he : 2*k*e= -1 := by
    dsimp [k,e]
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 (by norm_num : 0<(2:ℝ))).ne']
    nlinarith only [Real.sq_sqrt (show 0≤(2:ℝ) from by norm_num)]
  linear_combination (∫ u,d u ∂μ)*he

end WP.V5.Stage1.RegularizedHeat
