import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The oscillatory sharp cusp seam has the exact central Fourier mass
for compact Abel tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter

namespace WP.V5.Stage1.RegularizedHeat

/-- Integrating the sinc seam of a compact even Fourier test gives
exactly the central test value once the seam reaches beyond the support. -/
theorem compact_fourier_sine_boundary
    (f H : ℝ→ℝ) (hH : Integrable H) (hf : Integrable f)
    (hInv : ∀ t : ℝ, (∫ r : ℝ,H r*Real.cos (r*t))=2*Real.pi*f t)
    (hHalf : H 0=2*(∫ t in Ioi (0:ℝ), f t))
    {T L : ℝ} (hL : 0≤L) (hT : T≤L) (hfT : ∀ t>T, f t=0) :
    (∫ r : ℝ,H r*(Real.sin (L*r)/r))=Real.pi*H 0 := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) L)
  let P (r t : ℝ) := H r*Real.cos (r*t)
  have hMeas : AEStronglyMeasurable (Function.uncurry P) ((volume : Measure ℝ).prod ν) :=
    hH.aestronglyMeasurable.comp_fst.mul (by fun_prop)
  have hDom : Integrable (fun p : ℝ×ℝ => ‖H p.1‖) ((volume : Measure ℝ).prod ν) :=
    hH.norm.comp_fst _
  have hProd : Integrable (Function.uncurry P) ((volume : Measure ℝ).prod ν) := by
    apply hDom.mono' hMeas
    exact ae_of_all _ fun p => by
      change ‖H p.1*Real.cos (p.1*p.2)‖≤‖H p.1‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hRead : (fun r => H r*(Real.sin (L*r)/r)) =ᵐ[(volume : Measure ℝ)]
      fun r => ∫ t,P r t ∂ν := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ)] with r hr
    change H r*(Real.sin (L*r)/r) = ∫ t in Ioc (0:ℝ) L,H r*Real.cos (r*t)
    rw [integral_const_mul,←intervalIntegral.integral_of_le hL]
    congr 1
    have he := intervalIntegral.integral_comp_mul_left (f:=Real.cos) (a:=0) (b:=L) hr
    rw [integral_cos] at he
    simpa [div_eq_mul_inv,mul_comm] using he.symm
  rw [integral_congr_ae hRead,integral_integral_swap hProd]
  change (∫ t in Ioc (0:ℝ) L, ∫ r : ℝ,H r*Real.cos (r*t)) = _
  simp_rw [hInv]
  rw [integral_const_mul]
  have hEq : (∫ t in Ioc (0:ℝ) L,f t)=∫ t in Ioi (0:ℝ), f t := by
    rw [←Ioc_union_Ioi_eq_Ioi hL,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hf.integrableOn hf.integrableOn]
    have hZero : (∫ t in Ioi L,f t)=0 :=
      (setIntegral_congr_fun measurableSet_Ioi (fun t ht => hfT t (hT.trans_lt ht))).trans (by simp)
    rw [hZero,add_zero]
  rw [hEq,hHalf]
  ring

end WP.V5.Stage1.RegularizedHeat
