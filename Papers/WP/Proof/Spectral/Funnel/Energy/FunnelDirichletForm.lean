import Papers.WP.Proof.Spectral.Funnel.Energy.ModeProjection
import Mathlib.MeasureTheory.Integral.Prod

/-! Sharp Dirichlet form estimate on the physical period-one funnel cell. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open scoped _root_.Topology

private theorem radial_funnel_dirichlet_real
    (s a b : ℝ) (hs : 0 < s) (hab : a ≤ b)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (h₀ : a = 0 ∨ u a = 0) (h₁ : u b = 0) :
    (∫ r in a..b, ((1/4:ℝ) + 1/(4*Real.cosh r^2)) * (s*Real.cosh r) * (u r)^2) ≤
      ∫ r in a..b, (s*Real.cosh r) * (deriv u r)^2 := by
  let w (r : ℝ) := s*Real.cosh r
  let A (r : ℝ) := s/2*Real.sinh r
  let P (r : ℝ) := (1/4:ℝ) + 1/(4*Real.cosh r^2)
  let f (r : ℝ) := w r * (deriv u r)^2
  let g (r : ℝ) := P r * w r * (u r)^2
  let q (r : ℝ) := w r * (deriv u r + A r/w r*u r)^2
  let D (r : ℝ) := A r * (u r)^2
  let D' (r : ℝ) := s/2*Real.cosh r*(u r)^2 + A r*(2*u r*deriv u r)
  have hW (r : ℝ) : 0 < w r := mul_pos hs (Real.cosh_pos r)
  have hA (r : ℝ) : HasDerivAt A (s/2*Real.cosh r) r :=
    (Real.hasDerivAt_sinh r).const_mul _
  have hD (r : ℝ) : HasDerivAt D (D' r) r := by
    convert (hA r).mul (((hu.differentiable (by norm_num)) r).hasDerivAt.pow 2) using 1
    simp only [D',Pi.pow_apply]
    ring
  have hEq : f = fun r => q r + g r - D' r := by
    funext r
    dsimp only [f,q,g,D',P,w,A]
    have h := Real.cosh_sq_sub_sinh_sq r
    field_simp [hs.ne', (Real.cosh_pos r).ne']
    linear_combination (4*(u r)^2) * h
  have hUc := hu.continuous
  have hDu := hu.continuous_deriv (by norm_num)
  have hWc : Continuous w := continuous_const.mul Real.continuous_cosh
  have hAc : Continuous A := continuous_const.mul Real.continuous_sinh
  have hPc : Continuous P := continuous_const.add (continuous_const.div
    (continuous_const.mul (Real.continuous_cosh.pow 2))
    (fun r => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.cosh_pos r).ne')))
  have hQc : Continuous q :=
    hWc.mul ((hDu.add ((hAc.div hWc (fun r => (hW r).ne')).mul hUc)).pow 2)
  have hGc : Continuous g := (hPc.mul hWc).mul (hUc.pow 2)
  have hDc : Continuous D' :=
    ((continuous_const.mul Real.continuous_cosh).mul (hUc.pow 2)).add
      (hAc.mul ((continuous_const.mul hUc).mul hDu))
  have hIntD : (∫ r in a..b, D' r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r)
      (hDc.intervalIntegrable a b)]
    rcases h₀ with rfl | h₀
    · simp [D, A, h₁]
    · simp [D, h₀, h₁]
  change (∫ r in a..b, g r) ≤ ∫ r in a..b, f r
  rw [hEq]
  rw [intervalIntegral.integral_sub (f := fun r => q r + g r)
    ((hQc.add hGc).intervalIntegrable a b) (hDc.intervalIntegrable a b),
    intervalIntegral.integral_add (hQc.intervalIntegrable a b) (hGc.intervalIntegrable a b),
    hIntD,sub_zero]
  have hPos : 0 ≤ ∫ r in a..b, q r :=
    intervalIntegral.integral_nonneg hab (fun r _ => mul_nonneg (hW r).le (sq_nonneg _))
  linarith

/-- A genuine complex test mode with zero outer trace and either zero inner trace
or geodesic-waist inner boundary obeys the
sharp quarter energy bound over any physical radial interval. The exact
positive potential is the m = 0 term before the angular contribution. -/
theorem radial_funnel_mode_energy_of_waist_or_zero_trace
    (s a b : ℝ) (hs : 0 < s) (hab : a ≤ b)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (h₀ : a = 0 ∨ u a = 0) (h₁ : u b = 0) :
    (∫ r in a..b, ((1/4:ℝ) + 1/(4*Real.cosh r^2)) * (s*Real.cosh r) * ‖u r‖^2) ≤
      ∫ r in a..b, (s*Real.cosh r) * ‖deriv u r‖^2 := by
  let f : ℝ → ℝ := fun r => (u r).re
  let g : ℝ → ℝ := fun r => (u r).im
  have hf : ContDiff ℝ 1 f := Complex.reCLM.contDiff.comp hu
  have hg : ContDiff ℝ 1 g := Complex.imCLM.contDiff.comp hu
  have hfD (r : ℝ) : deriv f r = (deriv u r).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((hu.differentiable (by norm_num)) r).hasDerivAt).deriv
  have hgD (r : ℝ) : deriv g r = (deriv u r).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r ((hu.differentiable (by norm_num)) r).hasDerivAt).deriv
  have hF := radial_funnel_dirichlet_real s a b hs hab f hf (h₀.imp id (fun h => by simp [f, h])) (by simp [f,h₁])
  have hG := radial_funnel_dirichlet_real s a b hs hab g hg (h₀.imp id (fun h => by simp [g, h])) (by simp [g,h₁])
  have hW : Continuous (fun r => s * Real.cosh r) := continuous_const.mul Real.continuous_cosh
  have hP : Continuous (fun r => ((1/4:ℝ) + 1/(4*Real.cosh r^2)) * (s*Real.cosh r)) :=
    (continuous_const.add (continuous_const.div
      (continuous_const.mul (Real.continuous_cosh.pow 2))
      (fun r => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.cosh_pos r).ne')))).mul hW
  have hm (r : ℝ) : ‖u r‖^2 = (f r)^2 + (g r)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,f,g,pow_two]
  have he (r : ℝ) : ‖deriv u r‖^2 = (deriv f r)^2 + (deriv g r)^2 := by
    rw [hfD,hgD,←Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,pow_two]
  simp_rw [hm,he,mul_add]
  rw [intervalIntegral.integral_add
      (f := fun r => ((1/4:ℝ) + 1/(4*Real.cosh r^2)) * (s*Real.cosh r) * (f r)^2)
      (g := fun r => ((1/4:ℝ) + 1/(4*Real.cosh r^2)) * (s*Real.cosh r) * (g r)^2)
      ((hP.mul (hf.continuous.pow 2)).intervalIntegrable a b)
      ((hP.mul (hg.continuous.pow 2)).intervalIntegrable a b),
    intervalIntegral.integral_add
      (f := fun r => (s*Real.cosh r) * (deriv f r)^2)
      (g := fun r => (s*Real.cosh r) * (deriv g r)^2)
      ((hW.mul ((hf.continuous_deriv (by norm_num)).pow 2)).intervalIntegrable a b)
      ((hW.mul ((hg.continuous_deriv (by norm_num)).pow 2)).intervalIntegrable a b)]
  exact add_le_add hF hG

/-- The weighted Dirichlet form estimate with homogeneous edge traces. -/
theorem radial_funnel_dirichlet_mode_energy
    (s a b : ℝ) (hs : 0 < s) (hab : a ≤ b)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (h₀ : u a = 0) (h₁ : u b = 0) :
    (∫ r in a..b, ((1/4:ℝ) + 1/(4*Real.cosh r^2)) * (s*Real.cosh r) * ‖u r‖^2) ≤
      ∫ r in a..b, (s*Real.cosh r) * ‖deriv u r‖^2 :=
  radial_funnel_mode_energy_of_waist_or_zero_trace s a b hs hab u hu (Or.inr h₀) h₁

/-- On the literal period-one Fermi cell, every smooth complex test with
zero outer trace and either zero inner trace or geodesic-waist inner boundary satisfies the Dirichlet energy bound with quarter
threshold and the positive radial cosh potential. The angular contribution
uses the actual inverse metric coefficient. -/
theorem physical_fermi_smooth_energy_of_waist_or_zero_trace
    (s a b : ℝ) (hs : 0 < s) (hab : a ≤ b)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F)
    (h₀ : a = 0 ∨ ∀ θ ∈ Ico (0:ℝ) 1, F (a,θ) = 0)
    (h₁ : ∀ θ ∈ Ico (0:ℝ) 1, F (b,θ) = 0) :
    let W := fun r => s*Real.cosh r
    let μ := ((volume : Measure ℝ).restrict (Ioc a b)).prod
      ((volume : Measure ℝ).restrict (Ico 0 1))
    (∫ p, ((1/4:ℝ)+1/(4*Real.cosh p.1^2))*W p.1*‖F p‖^2 ∂μ) ≤
      ∫ p, W p.1*(‖radialPartial F p‖^2+(W p.1)^(-2:ℤ)*‖angularPartial F p‖^2) ∂μ := by
  dsimp only
  let W (r : ℝ) := s*Real.cosh r
  let P (r : ℝ) := (1/4:ℝ) + 1/(4*Real.cosh r^2)
  let μ := ((volume : Measure ℝ).restrict (Ioc a b)).prod
    ((volume : Measure ℝ).restrict (Ico 0 1))
  let M (p : ℝ × ℝ) := P p.1*W p.1*‖F p‖^2
  let E (p : ℝ × ℝ) := W p.1*‖radialPartial F p‖^2
  let A (p : ℝ × ℝ) := W p.1*(‖radialPartial F p‖^2+(W p.1)^(-2:ℤ)*‖angularPartial F p‖^2)
  have hW : Continuous W := continuous_const.mul Real.continuous_cosh
  have hPos (x : ℝ) : 0 < W x := mul_pos hs (Real.cosh_pos x)
  have hP : Continuous P := continuous_const.add (continuous_const.div
    (continuous_const.mul (Real.continuous_cosh.pow 2))
    (fun r => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.cosh_pos r).ne')))
  have hDeriv := hF.continuous_fderiv (by norm_num)
  have hR : Continuous (radialPartial F) := hDeriv.clm_apply continuous_const
  have hS : Continuous (angularPartial F) := hDeriv.clm_apply continuous_const
  have hMc : Continuous M := ((hP.comp continuous_fst).mul (hW.comp continuous_fst)).mul
    (hF.continuous.norm.pow 2)
  have hEc : Continuous E := (hW.comp continuous_fst).mul (hR.norm.pow 2)
  have hInvSq : Continuous (fun p : ℝ × ℝ => (W p.1)^(-2:ℤ)) := by
    simp only [zpow_neg]
    exact ((hW.comp continuous_fst).pow 2).inv₀ (fun p => pow_ne_zero _ (hPos p.1).ne')
  have hAc : Continuous A := (hW.comp continuous_fst).mul
    ((hR.norm.pow 2).add (hInvSq.mul (hS.norm.pow 2)))
  have hInt {Z : ℝ × ℝ → ℝ} (hZ : Continuous Z) : Integrable Z μ := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact (hZ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self)
  have hMC := hInt hMc
  have hEC := hInt hEc
  have hAC := hInt hAc
  change (∫ p, M p ∂μ) ≤ ∫ p, A p ∂μ
  refine (show (∫ p, M p ∂μ) ≤ ∫ p, E p ∂μ from ?_).trans
    (integral_mono hEC hAC (fun p => ?_))
  · dsimp only [μ] at *
    rw [integral_prod_symm M hMC,integral_prod_symm E hEC]
    apply integral_mono_ae hMC.integral_prod_right hEC.integral_prod_right
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with θ ht
    let f (r : ℝ) := F (r,θ)
    have hf : ContDiff ℝ 1 f := hF.comp (contDiff_id.prodMk contDiff_const)
    have hd (r : ℝ) : deriv f r = radialPartial F (r,θ) := by
      have hcurve : HasDerivAt (fun t : ℝ => (t,θ)) (1,0) r := by
        simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
      exact ((hF.differentiable (by norm_num) (r,θ)).hasFDerivAt.comp_hasDerivAt r hcurve).deriv
    have hRadial := radial_funnel_mode_energy_of_waist_or_zero_trace s a b hs hab f hf
      (h₀.imp id (fun h => h θ ht)) (h₁ θ ht)
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab] at hRadial
    simpa only [M,E,W,P,f,hd] using hRadial
  · change W p.1*‖radialPartial F p‖^2 ≤ W p.1*(‖radialPartial F p‖^2+
      (W p.1)^(-2:ℤ)*‖angularPartial F p‖^2)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (zpow_nonneg (hPos _).le _) (sq_nonneg _)))
      (hPos _).le

/-- The original period-one Fermi-cell bound with homogeneous radial traces. -/
theorem physical_fermi_smooth_dirichlet_energy
    (s a b : ℝ) (hs : 0 < s) (hab : a ≤ b)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F)
    (h₀ : ∀ θ ∈ Ico (0:ℝ) 1, F (a,θ) = 0)
    (h₁ : ∀ θ ∈ Ico (0:ℝ) 1, F (b,θ) = 0) :
    let W := fun r => s*Real.cosh r
    let μ := ((volume : Measure ℝ).restrict (Ioc a b)).prod
      ((volume : Measure ℝ).restrict (Ico 0 1))
    (∫ p, ((1/4:ℝ)+1/(4*Real.cosh p.1^2))*W p.1*‖F p‖^2 ∂μ) ≤
      ∫ p, W p.1*(‖radialPartial F p‖^2+(W p.1)^(-2:ℤ)*‖angularPartial F p‖^2) ∂μ :=
  physical_fermi_smooth_energy_of_waist_or_zero_trace s a b hs hab F hF (Or.inr h₀) h₁

end WP.V5.Spectral.FunnelModes
