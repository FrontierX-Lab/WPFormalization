import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The parabolic Abel logarithm has the exact constant term and its
boundary contributions vanish after subtracting the central value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The exact logarithmic decomposition of the physical hyperbolic
half-displacement on the positive ray. -/
theorem parabolic_log_sinh_decomposition {t : ℝ} (ht : 0<t) :
    Real.log (Real.sinh (t/2)) = t/2-Real.log 2+Real.log (1-Real.exp (-t)) := by
  have hE : 0<Real.exp (t/2) := Real.exp_pos _
  have hD : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have hEq : Real.sinh (t/2)=Real.exp (t/2)/2*(1-Real.exp (-t)) := by
    rw [Real.sinh_eq]
    have hEx : Real.exp (t/2)*Real.exp (-t)=Real.exp (-(t/2)) := by
      rw [←Real.exp_add]
      congr 1
      ring
    linarith only [hEx]
  rw [hEq,Real.log_mul (div_ne_zero hE.ne' two_ne_zero) hD.ne',
    Real.log_div hE.ne' two_ne_zero,Real.log_exp]

/-- The derivative of the logarithmic endpoint term is precisely the
original parabolic Bose denominator. -/
theorem hasDerivAt_parabolic_log_seam {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun u : ℝ => Real.log (1-Real.exp (-u))) (1/(Real.exp t-1)) t := by
  have hD : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have he := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hV : HasDerivAt (fun u : ℝ => 1-Real.exp (-u)) (Real.exp (-t)) t := by
    simpa only [Function.comp_apply,mul_neg,mul_one,neg_neg] using he.const_sub 1
  convert (Real.hasDerivAt_log hD.ne').comp t hV using 1
  · rfl
  · rw [Real.exp_neg] at hD ⊢
    have hE := (Real.exp_pos t).ne'
    have hE₁ := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    field_simp [hE,hE₁,hD.ne']

/-- The physical cusp logarithm times the height vanishes at its lower
endpoint. Its normalized logarithmic argument tends to one. -/
theorem tendsto_parabolic_log_mul_height_zero :
    Tendsto (fun t : ℝ => t*Real.log (1-Real.exp (-t))) (𝓝[>] 0) (𝓝 0) := by
  let G (t : ℝ) := 1-Real.exp (-t)
  have hG (t : ℝ) : HasDerivAt G (Real.exp (-t)) t := by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa only [G,Function.comp_apply,mul_neg,mul_one,neg_neg] using h.const_sub 1
  have hSlope : Tendsto (fun t : ℝ => G t/t) (𝓝[>] 0) (𝓝 1) := by
    have h := (hG 0).tendsto_slope_zero_right
    simpa [G,div_eq_mul_inv,mul_comm] using h
  have hLog : Tendsto (fun t : ℝ => Real.log (G t/t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hSlope
    rw [Real.log_one] at h
    exact h
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun t : ℝ => t*Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_comm,Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := ha.add (hId.mul hLog)
  simp only [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hT : 0<t := ht
  have hGT : 0<G t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT))
  change t*Real.log t+t*Real.log (G t/t)=t*Real.log (G t)
  rw [Real.log_div hGT.ne' hT.ne']
  ring

/-- Subtracting the central Abel value cancels the lower boundary of the
actual parabolic logarithm. -/
theorem tendsto_parabolic_log_with_centering (f : ℝ→ℝ) {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun t => (f 0-f t)*Real.log (1-Real.exp (-t))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hSlope : Tendsto (fun t : ℝ => (f 0-f t)/t) (𝓝[>] 0) (𝓝 (-d)) := by
    have h := hf.tendsto_slope_zero_right.const_mul (-1:ℝ)
    rw [neg_one_mul] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      simp [smul_eq_mul,div_eq_mul_inv]
      ring
  have h := hSlope.mul tendsto_parabolic_log_mul_height_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hT : 0<t := ht
  change (f 0-f t)/t*(t*Real.log (1-Real.exp (-t))) = _
  field_simp [hT.ne']

/-- Compact support supplies the upper endpoint cancellation even
though the centered profile itself need not vanish there. -/
theorem tendsto_parabolic_log_with_compact_tail
    (f : ℝ→ℝ) (T : ℝ) (hf : ∀ t>T, f t=0) :
    Tendsto (fun t => (f 0-f t)*Real.log (1-Real.exp (-t))) atTop (𝓝 0) := by
  have hE := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot :
    Tendsto (fun t : ℝ => -t) atTop atBot)
  have hA : Tendsto (fun t : ℝ => 1-Real.exp (-t)) atTop (𝓝 1) := by
    simpa only [sub_zero,Function.comp_apply] using tendsto_const_nhds.sub hE
  have hL : Tendsto (fun t : ℝ => Real.log (1-Real.exp (-t))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hA
    rw [Real.log_one] at h
    exact h
  have h := hL.const_mul (f 0)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop T] with t ht
  rw [hf t ht,sub_zero]

/-- The integration-by-parts logarithmic term fixes the sign of the
parabolic correction. The endpoint hypotheses refer to only the actual
logarithmic product, so the first factor can approach a nonzero value. -/
theorem parabolic_log_seam_parts
    (f f' : ℝ→ℝ) (hD : ∀ t>0, HasDerivAt f (f' t) t)
    (hI₀ : IntegrableOn (fun t => f' t*Real.log (1-Real.exp (-t))) (Ioi 0))
    (hI₁ : IntegrableOn (fun t => (f 0-f t)/(Real.exp t-1)) (Ioi 0))
    (hZero : Tendsto (fun t => (f 0-f t)*Real.log (1-Real.exp (-t))) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hInfinity : Tendsto (fun t => (f 0-f t)*Real.log (1-Real.exp (-t))) atTop (𝓝 0)) :
    -(∫ t in Ioi (0:ℝ), f' t*Real.log (1-Real.exp (-t))) =
      -(∫ t in Ioi (0:ℝ), (f 0-f t)/(Real.exp t-1)) := by
  let u (t : ℝ) := f 0-f t
  let u' (t : ℝ) := -f' t
  let v (t : ℝ) := Real.log (1-Real.exp (-t))
  let v' (t : ℝ) := 1/(Real.exp t-1)
  have hu (t : ℝ) (ht : t∈Ioi (0:ℝ)) : HasDerivAt u (u' t) t := (hD t ht).const_sub _
  have hv (t : ℝ) (ht : t∈Ioi (0:ℝ)) : HasDerivAt v (v' t) t := hasDerivAt_parabolic_log_seam ht
  have hA : IntegrableOn (u' * v) (Ioi (0:ℝ)) := by
    have hE : u' * v = -(fun t => f' t*Real.log (1-Real.exp (-t))) := by
      funext t
      exact neg_mul _ _
    rw [hE]
    exact hI₀.neg
  have hB : IntegrableOn (u * v') (Ioi (0:ℝ)) := by
    change IntegrableOn (fun t => (f 0-f t)*(1/(Real.exp t-1))) (Ioi (0:ℝ))
    simpa only [mul_one_div] using hI₁
  have h := integral_Ioi_deriv_mul_eq_sub hu hv (hA.add hB) hZero hInfinity
  change (∫ t in Ioi (0:ℝ), (u'*v) t+(u*v') t)=0-0 at h
  rw [integral_add hA hB,sub_self] at h
  simp only [u,u',v,v',Pi.mul_apply,neg_mul,mul_one_div,integral_neg] at h
  linarith only [h]

end WP.V5.Stage1.RegularizedHeat
