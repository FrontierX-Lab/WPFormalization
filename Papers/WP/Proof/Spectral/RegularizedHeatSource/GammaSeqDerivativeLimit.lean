import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Euler's genuine Gamma approximants can be differentiated on the
positive half-plane, and their derivative converges on the original
digamma integration line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open MeasureTheory Filter Set Asymptotics
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

private def gammaEulerCutoff (n : ℕ) (x : ℝ) : ℂ :=
  (Ioc (0:ℝ) (n:ℝ)).indicator (fun x => (((1-x/n)^n:ℝ):ℂ)) x

private theorem gammaEulerCutoff_measurable (n : ℕ) : Measurable (gammaEulerCutoff n) :=
  (by fun_prop : Measurable (fun x : ℝ => (((1-x/n)^n:ℝ):ℂ))).indicator measurableSet_Ioc

private theorem gammaEulerCutoff_norm_le_exp (n : ℕ) {x : ℝ} (hx : 0<x) :
    ‖gammaEulerCutoff n x‖≤Real.exp (-x) := by
  by_cases hn : x≤(n:ℝ)
  · have hN : 0<(n:ℝ) := hx.trans_le hn
    rw [gammaEulerCutoff,indicator_of_mem (show x∈Ioc (0:ℝ) (n:ℝ) from ⟨hx,hn⟩),Complex.norm_of_nonneg
      (pow_nonneg (sub_nonneg.mpr ((div_le_one₀ hN).mpr hn)) _)]
    exact Real.one_sub_div_pow_le_exp_neg hn
  · rw [gammaEulerCutoff,indicator_of_notMem (fun h => hn h.2),norm_zero]
    positivity

private theorem gammaEulerCutoff_integrable (n : ℕ) : Integrable (gammaEulerCutoff n) := by
  have hDom : Integrable ((Ioc (0:ℝ) (n:ℝ)).indicator fun _ => (1:ℝ)) :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  apply hDom.mono' (gammaEulerCutoff_measurable n).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    by_cases hx : x∈Ioc (0:ℝ) (n:ℝ)
    · rw [indicator_of_mem hx]
      exact (gammaEulerCutoff_norm_le_exp n hx.1).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le))
    · simp [gammaEulerCutoff,hx]

private theorem gammaEulerCutoff_tendsto_exp {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => gammaEulerCutoff n x) atTop (𝓝 (Real.exp (-x):ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto (Real.exp (-x))).comp (Real.tendsto_one_add_div_pow_exp (-x))
  apply h.congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  have hN : x≤(n:ℝ) := (Nat.ceil_le).mp hn
  rw [gammaEulerCutoff,indicator_of_mem (show x∈Ioc (0:ℝ) (n:ℝ) from ⟨hx,hN⟩)]
  simp only [Function.comp_apply,neg_div,sub_eq_add_neg]

private theorem gammaEulerCutoff_tendsto_one (n : ℕ) (hn : n≠0) :
    Tendsto (gammaEulerCutoff n) (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)) := by
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hc : Continuous (fun x : ℝ => (((1-x/n)^n:ℝ):ℂ)) := by fun_prop
  have ht : Tendsto (fun x : ℝ => (((1-x/n)^n:ℝ):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 ((((1-(0:ℝ)/n)^n:ℝ):ℂ))) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : (((1-(0:ℝ)/n)^n:ℝ):ℂ)=1 := by simp
  rw [h1] at ht
  apply ht.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds hN)] with x hx hxn
  exact (indicator_of_mem (show x∈Ioc (0:ℝ) (n:ℝ) from ⟨hx,hxn.le⟩)
    (fun t : ℝ => (((1-t/n)^n:ℝ):ℂ))).symm

/-- The derivative of the literal Euler cutoff Gamma approximant is the
corresponding physical log-weighted finite Mellin integral. -/
theorem hasDerivAt_original_gamma_sequence
    {s : ℂ} (hs : 0<s.re) {n : ℕ} (hn : n≠0) :
    HasDerivAt (fun z => Complex.GammaSeq z n)
      (∫ x in Ioi (0:ℝ), (x:ℂ)^(s-1)*(Real.log x:ℂ)*gammaEulerCutoff n x) s := by
  have hTop : gammaEulerCutoff n =O[atTop] (fun x : ℝ => x ^ (-(s.re+1))) := by
    rw [isBigO_iff]
    refine ⟨0,?_⟩
    filter_upwards [eventually_gt_atTop (n:ℝ)] with x hx
    simp [gammaEulerCutoff,notMem_Ioc_of_gt hx]
  have hAt : gammaEulerCutoff n =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x ^ (-0:ℝ)) := by
    simp only [neg_zero,Real.rpow_zero]
    exact isBigO_const_of_tendsto (gammaEulerCutoff_tendsto_one n hn) one_ne_zero
  have hLoc : LocallyIntegrableOn (gammaEulerCutoff n) (Ioi (0:ℝ)) :=
    (gammaEulerCutoff_integrable n).integrableOn.locallyIntegrableOn
  have h := (mellin_hasDerivAt_of_isBigO_rpow hLoc hTop (lt_add_one _) hAt hs).2
  have he : ∀ᶠ z in 𝓝 s, Complex.GammaSeq z n=mellin (gammaEulerCutoff n) z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    rw [Complex.GammaSeq_eq_approx_Gamma_integral hz hn,intervalIntegral.integral_of_le (Nat.cast_nonneg _),mellin]
    let G (x : ℝ) := (((1-x/n)^n:ℝ):ℂ)*(x:ℂ)^(z-1)
    have hInd : (fun x : ℝ => (x:ℂ)^(z-1) • gammaEulerCutoff n x)=(Ioc (0:ℝ) (n:ℝ)).indicator G := by
      funext x
      by_cases hx : x∈Ioc (0:ℝ) (n:ℝ)
      · simp [gammaEulerCutoff,hx,G,smul_eq_mul,mul_comm]
      · simp [gammaEulerCutoff,hx]
    rw [hInd,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  simp only [mellin,smul_eq_mul,Complex.real_smul,mul_assoc]

/-- Derivatives of the original cutoff Euler approximation converge
on the exact line used by the printed parabolic digamma term. -/
theorem tendsto_original_gamma_sequence_derivative_one_line
    (s : ℂ) (hPos : 0<s.re) :
    Tendsto (fun n : ℕ => deriv (fun z => Complex.GammaSeq z n) s) atTop (𝓝 (deriv Complex.Gamma s)) := by
  let F (n : ℕ) (x : ℝ) := (x:ℂ)^(s-1)*(Real.log x:ℂ)*gammaEulerCutoff n x
  let E (x : ℝ) := (x:ℂ)^(s-1)*(Real.log x:ℂ)*(Real.exp (-x):ℂ)
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have hDer := (Complex.hasDerivAt_GammaIntegral hPos).congr_of_eventuallyEq
    (by filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hPos] with z hz
        exact Complex.Gamma_eq_integral hz)
  have hRef : deriv Complex.Gamma s=∫ x,E x ∂μ := by
    rw [hDer.deriv]
    simp only [E,μ,mul_assoc]
  have hSeq : (fun n : ℕ => ∫ x,F n x ∂μ)=ᶠ[atTop]
      (fun n : ℕ => deriv (fun z => Complex.GammaSeq z n) s) := by
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    exact (hasDerivAt_original_gamma_sequence hPos hn).deriv.symm
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hP : ContinuousOn (fun x : ℝ => (x:ℂ)^(s-1)) (Ioi (0:ℝ)) :=
      Complex.continuous_ofReal.continuousOn.cpow_const (fun _ hx => Complex.ofReal_mem_slitPlane.mpr hx)
    exact ((hP.aestronglyMeasurable measurableSet_Ioi).mul
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable).mul
      (gammaEulerCutoff_measurable n).aestronglyMeasurable
  have hD (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖≤‖E x‖ := by
    rw [show μ=(volume : Measure ℝ).restrict (Ioi (0:ℝ)) from rfl,
      ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => by
      dsimp only [F,E]
      simp only [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (gammaEulerCutoff_norm_le_exp n hx) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hInt : Integrable (fun x => ‖E x‖) μ := by
    let g (x : ℝ) := (Real.exp (-x):ℂ)
    have hLoc : LocallyIntegrableOn g (Ioi (0:ℝ)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.locallyIntegrableOn
        measurableSet_Ioi
    have hTop : g=O[atTop] (fun x : ℝ => x ^ (-(s.re+1))) := by
      rw [←isBigO_norm_left]
      simp_rw [g,Complex.norm_real,isBigO_norm_left]
      simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one _).isBigO
    have hAt : g=O[𝓝[>] (0:ℝ)] (fun x : ℝ => x ^ (-0:ℝ)) := by
      simp only [neg_zero,Real.rpow_zero]
      have h : Continuous g := Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
      have hT : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)) := by
        simpa only [g,neg_zero,Real.exp_zero,Complex.ofReal_one] using
          (h.tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      have hO := isBigO_const_of_tendsto hT (one_ne_zero : (1:ℂ)≠0)
      simpa only [isBigO_iff,norm_one] using hO
    have hM := (mellin_hasDerivAt_of_isBigO_rpow hLoc hTop (lt_add_one _) hAt hPos).1
    change Integrable (fun x : ℝ => (x:ℂ)^(s-1) • (Real.log x • g x)) μ at hM
    simp only [smul_eq_mul,Complex.real_smul,g,←mul_assoc] at hM
    exact hM.norm
  have hConv : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (E x)) := by
    rw [show μ=(volume : Measure ℝ).restrict (Ioi (0:ℝ)) from rfl,
      ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => (gammaEulerCutoff_tendsto_exp hx).const_mul _
  rw [hRef]
  exact (tendsto_integral_of_dominated_convergence (fun x => ‖E x‖) hMeas hInt hD hConv).congr' hSeq

end WP.V5.Stage1.RegularizedHeat
