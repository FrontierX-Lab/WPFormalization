import Papers.WP.Proof.Spectral.RegularizedHeatSource.ParabolicCosineFubini
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ParabolicLogBoundary

/-! The finite physical parabolic Abel term gives exactly the digamma
integral, the log-two contribution and the central Fourier value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat

/-- The original logarithmic endpoint is integrable against a derivative
of any smooth compact Abel profile. -/
theorem integrable_parabolic_log_deriv_compact
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (T : ℝ) (hfT : ∀ t>T, f t=0) :
    IntegrableOn (fun t => deriv f t*Real.log (1-Real.exp (-t))) (Ioi 0) := by
  let U := max T 1
  have hU : 0≤U := zero_le_one.trans (le_max_right _ _)
  have hDeriv := hf.continuous_deriv (by simp)
  have hLogM : Measurable (fun t : ℝ => Real.log (1-Real.exp (-t))) :=
    Real.measurable_log.comp (by fun_prop)
  have hMeas := hDeriv.measurable.mul hLogM
  rw [←Ioc_union_Ioi_eq_Ioi hU,integrableOn_union]
  constructor
  · obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hDeriv.continuousOn : ContinuousOn (deriv f) (Icc 0 U))
    have hB : 0≤M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hU⟩)
    have hLinear : IntegrableOn (fun t : ℝ => t) (Ioc 0 U) (volume : Measure ℝ) :=
      (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hLog : IntegrableOn Real.log (Ioc 0 U) (volume : Measure ℝ) :=
      (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=U)).1
    apply ((hLinear.add hLog.norm).const_mul M).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hQ : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht.1))
    have hUpper : Real.log (1-Real.exp (-t))≤0 :=
      Real.log_nonpos hQ.le (sub_le_self 1 (Real.exp_pos _).le)
    have hCompare : t*Real.exp (-t)≤1-Real.exp (-t) := by
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos t)).mpr
      rw [sub_mul,one_mul,inv_mul_cancel₀ (Real.exp_pos t).ne']
      linarith only [Real.add_one_le_exp t]
    have hLower := Real.log_le_log (mul_pos ht.1 (Real.exp_pos _)) hCompare
    rw [Real.log_mul ht.1.ne' (Real.exp_pos _).ne',Real.log_exp] at hLower
    have hAbs : ‖Real.log (1-Real.exp (-t))‖≤t+‖Real.log t‖ := by
      rw [Real.norm_eq_abs,abs_of_nonpos hUpper,Real.norm_eq_abs]
      linarith only [hLower,neg_abs_le (Real.log t)]
    change ‖deriv f t*Real.log (1-Real.exp (-t))‖≤M*(t+‖Real.log t‖)
    rw [norm_mul]
    exact mul_le_mul (hM t ⟨ht.1.le,ht.2⟩) hAbs (norm_nonneg _) hB
  · have hZ : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi U) := integrable_zero ℝ ℝ (volume.restrict (Ioi U))
    apply hZ.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htu : T<t := (le_max_left _ _).trans_lt ht
    have hEv : f=ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
      filter_upwards [Ioi_mem_nhds htu] with v hv
      exact hfT v hv
    simp [hEv.deriv_eq]

/-- The physical renormalized parabolic Abel term in the exact trace
normalization. The displayed hypotheses are ordinary Fourier inversion
and the integrability of the physical logarithmic Abel transform. -/
theorem parabolic_abel_fourier_constant
    (f H : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (T : ℝ) (hfT : ∀ t>T, f t=0)
    (hH : Integrable H) (hH₂ : Integrable (fun r => ‖H r‖*r^2))
    (hInv : ∀ t : ℝ, (∫ r : ℝ,H r*Real.cos (r*t))=2*Real.pi*f t)
    (hHalf : H 0=2*(∫ t in Ioi (0:ℝ), f t)) :
    -(∫ t in Ioi (0:ℝ), deriv f t*(Real.eulerMascheroniConstant+Real.log (Real.sinh (t/2)))) =
      H 0/4-(1/(2*Real.pi))*∫ r : ℝ, H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2) := by
  obtain ⟨hHC,hSeam,hFourier⟩ := parabolic_cosine_fourier_interchange f H hH hH₂ hInv
  have hLog := integrable_parabolic_log_deriv_compact f hf T hfT
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have hLogEq := parabolic_log_seam_parts f (deriv f) (fun t _ => hd t) hLog hSeam
    (tendsto_parabolic_log_with_centering f (hd 0)) (tendsto_parabolic_log_with_compact_tail f T hfT)
  have hI₁ : Integrable (deriv f) :=
    (hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hfc.deriv
  have hI₂ : Integrable (fun t => t*deriv f t) := by
    apply (continuous_id.mul (hf.continuous_deriv (by simp))).integrable_of_hasCompactSupport
    apply hfc.deriv.mono'
    intro x hx
    exact subset_tsupport _ (fun h => hx (by simp [h]))
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  let q (t : ℝ) := t*f t
  have hqa (t : ℝ) : HasDerivAt q (t*deriv f t+f t) t := by
    convert (hasDerivAt_id t).mul (hd t) using 1
    · rfl
    · simp only [id_eq,one_mul]
      ring
  have hqTop : Tendsto q atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop T] with t ht
    simp [q,hfT t ht]
  have hq0 : ContinuousWithinAt q (Ici 0) 0 := (hqa 0).continuousAt.continuousWithinAt
  have hMoment := integral_Ioi_of_hasDerivAt_of_tendsto hq0 (fun t _ => hqa t)
    (hI₂.add hfI).integrableOn hqTop
  rw [integral_add hI₂.integrableOn hfI.integrableOn] at hMoment
  simp only [q,zero_mul,sub_self] at hMoment
  have hF := hfc.integral_Ioi_deriv_eq (hf.of_le (by simp)) (b:=0)
  let C := Real.eulerMascheroniConstant-Real.log 2
  have hMain : (∫ t in Ioi (0:ℝ), deriv f t*(Real.eulerMascheroniConstant+Real.log (Real.sinh (t/2)))) =
      (1/2)*(∫ t in Ioi (0:ℝ), t*deriv f t)+C*(∫ t in Ioi (0:ℝ), deriv f t)+
        (∫ t in Ioi (0:ℝ), deriv f t*Real.log (1-Real.exp (-t))) := by
    calc
      _ = ∫ t in Ioi (0:ℝ), (1/2)*(t*deriv f t)+C*deriv f t+
          deriv f t*Real.log (1-Real.exp (-t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change deriv f t*(Real.eulerMascheroniConstant+Real.log (Real.sinh (t/2)))=_
        rw [parabolic_log_sinh_decomposition ht]
        dsimp only [C]
        ring
      _ = _ := by
        have he := integral_add ((hI₂.const_mul (1/2)).add (hI₁.const_mul C)).integrableOn hLog
        simp only [Pi.add_apply] at he
        rw [he,integral_add (hI₂.const_mul (1/2)).integrableOn (hI₁.const_mul C).integrableOn,
          integral_const_mul,integral_const_mul]
  have hShift (r : ℝ) : H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2)=
      H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.eulerMascheroniConstant)-C*H r := by
    dsimp [C]
    ring
  have hZero : (∫ r : ℝ,H r)=2*Real.pi*f 0 := by simpa using hInv 0
  simp_rw [hShift]
  rw [integral_sub hHC (hH.const_mul C),integral_const_mul,hFourier,hZero,hMain]
  have hMoment' : (∫ t in Ioi (0:ℝ), t*deriv f t)=-(∫ t in Ioi (0:ℝ),f t) :=
    eq_neg_of_add_eq_zero_left hMoment
  rw [hF,hMoment',neg_injective hLogEq,hHalf]
  field_simp [Real.pi_ne_zero]
  ring

end WP.V5.Stage1.RegularizedHeat
