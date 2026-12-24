import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactFourierSineBoundary
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The oscillatory boundary of the actual critical trace converges to
the threshold scattering trace with its exact Fourier normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ComplexConjugate Topology FourierTransform

namespace WP.V5.Stage1.RegularizedHeat

/-- The exact real oscillatory quotient in the critical Maaß–Selberg identity. -/
def criticalFourierSeam (b : ℝ→ℂ) (L r : ℝ) : ℝ :=
  ((conj (b r)*Complex.exp ((L*r:ℝ)*Complex.I)-
    b r*Complex.exp (-(L*r:ℝ)*Complex.I))/(2*(r:ℂ)*Complex.I)).re

private theorem real_frequency_rl (F : ℝ→ℂ) :
    Tendsto (fun L : ℝ => ∫ r : ℝ,F r*Complex.exp ((L*r:ℝ)*Complex.I)) atTop (𝓝 0) := by
  let c := (2*Real.pi)⁻¹
  have hc : 0<c := inv_pos.mpr (by positivity)
  have hC : Tendsto (fun L : ℝ => -(c*L)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).mono_right atBot_le_cocompact
  have h := (Real.zero_at_infty_fourier F).comp hC
  apply h.congr'
  apply Eventually.of_forall
  intro L
  change 𝓕 F (-(c*L))=_
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with r
  have he : -2*Real.pi*r*(-(c*L))=L*r := by
    dsimp only [c]
    field_simp [Real.pi_ne_zero]
  simp only [smul_eq_mul,he]
  ring

/-- Subtracting the real threshold coefficient leaves a uniformly bounded
quotient, by differentiability at the actual threshold and boundedness
on the line. -/
theorem bounded_scattering_trace_slope
    (b : ℝ→ℂ) (d : ℂ) (hD : HasDerivAt b d 0)
    (B : ℝ) (hB : 0≤B) (hBound : ∀ r,‖b r‖≤B) :
    ∃ M : ℝ, 0≤M ∧ ∀ r, ‖(r⁻¹:ℝ) • (b r-b 0)‖≤M := by
  have h := hD.tendsto_slope_zero.norm
  have hNear : ∀ᶠ r in 𝓝[≠] (0:ℝ), ‖(r⁻¹:ℝ) • (b r-b 0)‖<‖d‖+1 := by
    simpa only [zero_add] using h.eventually (Iio_mem_nhds (lt_add_one ‖d‖))
  obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hNear)
  let M := max (‖d‖+1) (2*B/ε)
  refine ⟨M,by dsimp [M]; positivity,fun r => ?_⟩
  by_cases hr : r=0
  · subst r
    simpa only [inv_zero,zero_smul,norm_zero] using (show 0≤M from
      (show 0≤‖d‖+1 by positivity).trans (le_max_left _ _))
  by_cases hR : |r|<ε
  · exact (hεb r (by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hR)
      (by simpa using hr)).le.trans (le_max_left _ _)
  · rw [norm_smul,Real.norm_eq_abs,abs_inv]
    apply le_trans _ (le_max_right _ _)
    calc
      |r|⁻¹*‖b r-b 0‖ ≤ |r|⁻¹*(2*B) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hBound r,hBound 0]))
          (inv_nonneg.mpr (abs_nonneg _))
      _ ≤ ε⁻¹*(2*B) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hε (le_of_not_gt hR)) (by positivity)
      _ = _ := by ring

/-- The physical sharp boundary contributes the central Fourier value
times the real trace of the unchanged threshold scattering matrix. -/
theorem critical_fourier_seam_limit
    (f H : ℝ→ℝ) (hH : Integrable H) (hf : Integrable f)
    (hInv : ∀ t : ℝ,(∫ r : ℝ,H r*Real.cos (r*t))=2*Real.pi*f t)
    (hHalf : H 0=2*(∫ t in Ioi (0:ℝ),f t))
    (T : ℝ) (hfT : ∀ t>T,f t=0)
    (b : ℝ→ℂ) (hb : Continuous b) (d : ℂ) (hD : HasDerivAt b d 0)
    (B : ℝ) (hB : 0≤B) (hBound : ∀ r,‖b r‖≤B) (hZero : (b 0).im=0) :
    Tendsto (fun L : ℝ => ∫ r : ℝ,H r*criticalFourierSeam b L r) atTop
      (𝓝 ((b 0).re*Real.pi*H 0)) := by
  let a := (b 0).re
  let g (r : ℝ) := (r⁻¹:ℝ) • (b r-b 0)
  let F (r : ℝ) := (H r:ℂ)*conj (g r)
  obtain ⟨M,hM,hM'⟩ := bounded_scattering_trace_slope b d hD B hB hBound
  have hg : Measurable g := measurable_id.inv.smul (hb.measurable.sub measurable_const)
  have hF : Integrable F := by
    apply (hH.norm.const_mul M).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hH.aestronglyMeasurable).mul
        ((Complex.continuous_conj.measurable.comp hg).aestronglyMeasurable))
    exact ae_of_all _ fun r => by
      change ‖(H r:ℂ)*conj (g r)‖≤M*‖H r‖
      rw [norm_mul,Complex.norm_real,Complex.norm_conj,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM' r) (norm_nonneg _)
  let e (L r : ℝ) := Complex.exp ((L*r:ℝ)*Complex.I)
  have hExpNorm (L r : ℝ) : ‖e L r‖=1 := by
    simp [e,Complex.norm_exp,Complex.mul_re]
  have hR (L : ℝ) : Integrable (fun r => F r*e L r) := by
    apply hF.norm.mono' (hF.aestronglyMeasurable.mul (by fun_prop : Continuous (e L)).aestronglyMeasurable)
    exact ae_of_all _ fun r => by
      change ‖F r*e L r‖≤‖F r‖
      rw [norm_mul,hExpNorm,mul_one]
  have hRLim : Tendsto (fun L : ℝ => ∫ r : ℝ,(F r*e L r).im) atTop (𝓝 0) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp (real_frequency_rl F)
    have h' : Tendsto (fun L : ℝ => (∫ r,F r*e L r).im) atTop (𝓝 0) := h
    exact h'.congr' (Eventually.of_forall fun L => ((Complex.imCLM).integral_comp_comm (hR L)).symm)
  have hSin (L : ℝ) : Integrable (fun r : ℝ => H r*(Real.sin (L*r)/r)) := by
    apply (hH.norm.const_mul |L|).mono'
      (hH.aestronglyMeasurable.mul
        ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).div
          measurable_id).aestronglyMeasurable)
    filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ)] with r hr
    have hAbs : |Real.sin (L*r)/r|≤|L| := by
      rw [abs_div]
      apply (div_le_iff₀ (abs_pos.mpr hr)).mpr
      exact Real.abs_sin_le_abs.trans_eq (abs_mul _ _)
    change ‖H r*(Real.sin (L*r)/r)‖≤|L| *‖H r‖
    rw [norm_mul,Real.norm_eq_abs (Real.sin (L*r)/r),mul_comm |L|]
    exact mul_le_mul_of_nonneg_left hAbs (norm_nonneg _)
  have hE (L r : ℝ) (hr : r≠0) :
      H r*criticalFourierSeam b L r=a*(H r*(Real.sin (L*r)/r))+(F r*e L r).im := by
    have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr
    have hConj : conj (e L r)=Complex.exp (-(L*r:ℝ)*Complex.I) := by
      simp only [e,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
        mul_neg,neg_mul]
    let Z := conj (b r)*e L r
    have hZ : Z-conj Z=((2:ℝ)*Z.im:ℝ)*Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
    have hB0 : b 0=(a:ℂ) := by
      apply Complex.ext <;> simp [a,hZero]
    have hBr : b r=(a:ℂ)+(r:ℂ)*g r := by
      rw [←hB0]
      dsimp [g]
      rw [Complex.ofReal_inv]
      field_simp [hrC] <;> ring
    have hDiv : ((Z-conj Z)/(2*(r:ℂ)*Complex.I)).re=Z.im/r := by
      rw [hZ]
      change _ = _
      rw [show ((2*Z.im:ℝ):ℂ)*Complex.I/(2*(r:ℂ)*Complex.I)=((Z.im/r:ℝ):ℂ) by
        push_cast
        field_simp [hrC,Complex.I_ne_zero],Complex.ofReal_re]
    have hReadZ : Z.im=a*Real.sin (L*r)+r*(conj (g r)*e L r).im := by
      dsimp only [Z]
      rw [hBr]
      simp only [map_add,map_mul,Complex.conj_ofReal,add_mul,mul_assoc,Complex.add_im,Complex.mul_im,
        Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
      rw [show (e L r).im=Real.sin (L*r) from Complex.exp_ofReal_mul_I_im (L*r)]
    have hRead : criticalFourierSeam b L r=Z.im/r := by
      unfold criticalFourierSeam
      rw [←hConj]
      simpa only [Z,map_mul,starRingEnd_self_apply] using hDiv
    rw [hRead,hReadZ]
    have hIm : (F r*e L r).im=H r*(conj (g r)*e L r).im := by
      simp [F,mul_assoc,Complex.mul_im]
    rw [hIm]
    field_simp [hr]
  have hLim :
      Tendsto (fun L : ℝ => a*(Real.pi*H 0)+(∫ r : ℝ,(F r*e L r).im)) atTop
        (𝓝 (a*Real.pi*H 0)) := by
    simpa only [add_zero,mul_assoc] using hRLim.const_add (a*(Real.pi*H 0))
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (max 0 T)] with L hL
  have hHL := compact_fourier_sine_boundary f H hH hf hInv hHalf
    (le_trans (le_max_left _ _) hL) (le_trans (le_max_right _ _) hL) hfT
  have hIm : Integrable (fun r => (F r*e L r).im) := (hR L).im
  rw [←hHL,←integral_const_mul,←integral_add ((hSin L).const_mul _) hIm]
  exact integral_congr_ae ((volume : Measure ℝ).ae_ne (0:ℝ) |>.mono fun r hr => (hE L r hr).symm)

end WP.V5.Stage1.RegularizedHeat
