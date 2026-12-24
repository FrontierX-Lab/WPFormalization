import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.LargeTimeVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The plane part of the original Mellin integral on its initial half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP.Task2.CoefficientsWindows
open scoped _root_.Topology

private theorem plane_gaussian_norm_scaling (t : ℝ) (ht : 0<t) :
    (∫ r : ℝ, ‖(r:ℂ)*Complex.exp (-(t:ℂ)*(r:ℂ)^2)‖) =
      (∫ r : ℝ, ‖(r:ℂ)*Complex.exp (-(1:ℂ)*(r:ℂ)^2)‖)/t := by
  let c := Real.sqrt t
  have hc : 0<c := Real.sqrt_pos.mpr ht
  have hc₂ : c*c=t := Real.mul_self_sqrt ht.le
  let G (r : ℝ) := ‖(r:ℂ)*Complex.exp (-(1:ℂ)*(r:ℂ)^2)‖
  have hNorm (s r : ℝ) :
      ‖(r:ℂ)*Complex.exp (-(s:ℂ)*(r:ℂ)^2)‖=|r| * Real.exp (-s*r^2) := by
    rw [norm_mul,norm_cexp_neg_mul_sq,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  have hG (r : ℝ) : G r = |r| * Real.exp (-r^2) := by
    simpa only [G,Complex.ofReal_one,neg_one_mul] using hNorm 1 r
  have hFun (r : ℝ) :
      ‖(r:ℂ)*Complex.exp (-(t:ℂ)*(r:ℂ)^2)‖=G (c*r)/c := by
    rw [hNorm,hG,abs_mul,abs_of_pos hc,show (c*r)^2=t*r^2 by rw [mul_pow,pow_two c,hc₂]]
    field_simp
  simp_rw [hFun]
  rw [integral_div,Measure.integral_comp_mul_left,abs_of_nonneg (inv_nonneg.mpr hc.le),smul_eq_mul]
  change (c⁻¹*(∫ r : ℝ, G r))/c = (∫ r : ℝ, G r)/t
  rw [←div_eq_inv_mul,div_div,hc₂]

/-- The actual hyperbolic-plane heat term has at most the order-one
small-time singularity fixed by its Gaussian integral. -/
theorem plane_heat_at_most_inverse_time :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → ‖hyperbolicPlaneHeatDensity (t:ℂ)‖ ≤ C/t := by
  let V := ∫ r : ℝ, ‖(r:ℂ)*Complex.exp (-(1:ℂ)*(r:ℂ)^2)‖
  have hv : 0≤V := integral_nonneg (fun _ => norm_nonneg _)
  let C := 1+(1/(4*Real.pi))*V
  refine ⟨C,by dsimp [C]; positivity,fun t ht => ?_⟩
  have h := hyperbolicPlaneHeatDensity_bound t ht (t:ℂ) (by simp only [Complex.ofReal_re,le_refl])
  rw [plane_gaussian_norm_scaling t ht] at h
  refine h.trans ?_
  have he' : Real.exp (-t/4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ (1/(4*Real.pi))*1*(V/t) := by gcongr
    _ = ((1/(4*Real.pi))*V)/t := by ring
    _ ≤ C/t := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht.le

/-- On the original domain Re(w)>1 the full plane Mellin integral is
genuinely Bochner integrable. -/
theorem plane_heat_mellin_integrable (w : ℂ) (hw : 1<w.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ)) (Ioi 0) := by
  obtain ⟨Cs,hCs,hSmall⟩ := plane_heat_at_most_inverse_time
  obtain ⟨Cl,hCl,hLarge⟩ := hyperbolic_plane_heat_density_exponential
  let f (t : ℝ) := (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ)
  have hPow : ContinuousOn (fun t : ℝ => (t:ℂ)^(w-1)) (Ioi 0) := by
    intro t ht
    have hz : (t:ℂ) ∈ Complex.slitPlane := Or.inl (by rw [Complex.ofReal_re]; exact ht)
    exact ((continuousAt_cpow_const hz).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hCont : ContinuousOn f (Ioi 0) := hPow.mul plane_heat_continuousOn_pos
  have hBase (t : ℝ) (ht : 0<t) : ‖(t:ℂ)^(w-1)‖=t^(w.re-1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re]
  have hFirst : IntegrableOn f (Ioc (0:ℝ) 1) := by
    have hr : -1 < w.re-2 := by linarith
    have hR := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) hr).1.const_mul Cs
    refine hR.mono' ((hCont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with t ht
    change ‖f t‖ ≤ Cs*t^(w.re-2)
    rw [show ‖f t‖=‖(t:ℂ)^(w-1)‖*‖hyperbolicPlaneHeatDensity (t:ℂ)‖ from norm_mul _ _,
      hBase t ht.1]
    calc
      _ ≤ t^(w.re-1)*(Cs/t) :=
        mul_le_mul_of_nonneg_left (hSmall t ht.1) (Real.rpow_nonneg ht.1.le _)
      _ = Cs*(t^(w.re-1)/t) := by ring
      _ = _ := by rw [←Real.rpow_sub_one ht.1.ne',show (w.re-1)-1=w.re-2 by ring]
  have hSecond : IntegrableOn f (Ioi (1:ℝ)) := by
    have hr : -1 < w.re-1 := by linarith
    have hR : IntegrableOn (fun t : ℝ => Cl*(t^(w.re-1)*Real.exp (-t/4))) (Ioi 1) := by
      have h : IntegrableOn (fun t : ℝ => Cl*(t^(w.re-1)*Real.exp (-(1/4:ℝ)*t^(1:ℝ)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (b:=1/4) hr one_pos
          (by norm_num)).const_mul Cl
      apply (h.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun _ measurableSet_Ioi
      intro t _
      simp only [Real.rpow_one,show -(1/4:ℝ)*t=-t/4 by ring]
    refine hR.mono' ((hCont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with t ht
    have ht₀ : 0<t := zero_lt_one.trans ht
    change ‖f t‖ ≤ Cl*(t^(w.re-1)*Real.exp (-t/4))
    rw [show ‖f t‖=‖(t:ℂ)^(w-1)‖*‖hyperbolicPlaneHeatDensity (t:ℂ)‖ from norm_mul _ _,
      hBase t ht₀]
    calc
      _ ≤ t^(w.re-1)*(Cl*Real.exp (-t/4)) :=
        mul_le_mul_of_nonneg_left (hLarge t ht.le) (Real.rpow_nonneg ht₀.le _)
      _ = _ := by ring
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hFirst.union hSecond

/-- The subtracted constant mode contributes exactly (1/w) to the
original high-half-plane integral on the small-time interval. -/
theorem small_time_cpow_integral (w : ℂ) (hw : 1<w.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)) (Ioc 0 1) ∧
      (∫ t in Ioc (0:ℝ) 1, (t:ℂ)^(w-1))=w⁻¹ := by
  have hr : -1 < (w-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h,Complex.zero_re] at hw
    linarith
  exact ⟨(intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=1) hr).1, by
    rw [←intervalIntegral.integral_of_le zero_le_one,integral_cpow (Or.inl hr),
      sub_add_cancel,Complex.ofReal_one,Complex.ofReal_zero,Complex.one_cpow,Complex.zero_cpow hw₀,
      sub_zero,one_div]⟩

/-- The original zero-mode subtraction and normalization agree on the
convergent half-plane with the entire reciprocal-Gamma correction. -/
theorem orbital_high_mellin_correction (w j : ℂ) (hw : 1<w.re) :
    (Complex.Gamma w)⁻¹*(j-w⁻¹)=(w*j-1)/Complex.Gamma (1+w) := by
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h,Complex.zero_re] at hw
    linarith
  rw [add_comm 1 w,Complex.Gamma_add_one w hw₀,div_eq_mul_inv,mul_inv_rev]
  have h : (w*j-1)*w⁻¹ = j-w⁻¹ := by
    field_simp
  rw [←mul_assoc,mul_right_comm (w*j-1),h,mul_comm]

end WP.V5.Stage1.RegularizedHeat
