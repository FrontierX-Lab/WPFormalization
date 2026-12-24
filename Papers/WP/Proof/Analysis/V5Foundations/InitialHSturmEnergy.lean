import Papers.WP.Proof.Analysis.V5Foundations.ActualInitialHTrigonometry
import Papers.WP.Proof.Analysis.KernelZeroValues
import Papers.WP.Proof.Analysis.BesselSturmEnergy
/-! A regular radial Sturm identity for the literal initial H kernel.
The weight t^4 is the regularized equivalent of the printed spherical-Bessel
energy argument; no zero-location or spectral conclusion is a premise. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis Complex Set MeasureTheory Filter
open scoped Topology

lemma initial_h_ode (z : ℂ) :
    2*z*deriv (deriv (H 0)) z+5*deriv (H 0) z+H 0 z=0 := by
  have hf := H_differentiable 0
  have hf' : Differentiable ℂ (deriv (H 0)) := fun z => (hf.analyticAt z).deriv.differentiableAt
  have he : (K 0) = fun z => H 0 z+2/3*z*deriv (H 0) z := funext (kernel_differential 0)
  have hd := ((hf z).hasDerivAt).add
    ((((hasDerivAt_id z).const_mul (2/3:ℂ))).mul ((hf' z).hasDerivAt))
  change HasDerivAt (fun z => H 0 z+2/3*z*deriv (H 0) z) _ z at hd
  rw [← he] at hd
  have hk := H_zero_eq_K_deriv z
  rw [hd.deriv] at hk
  dsimp only [id_eq] at hk
  linear_combination hk

lemma radial_four_energy (u v : ℝ → ℂ) (w : ℂ)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (v t) t)
    (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (hode : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => (t:ℂ)^4*v t) (-w*(t:ℂ)^4*u t) t)
    (hu1 : u 1=0) :
    w*Complex.ofReal (∫ t : ℝ in 0..1, t^4*Complex.normSq (u t))=
      Complex.ofReal (∫ t : ℝ in 0..1, t^4*Complex.normSq (v t)) := by
  have huc : ContinuousOn u (Icc (0:ℝ) 1) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hA : ContinuousOn (fun t => t^4*Complex.normSq (u t)) (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow 4).mul (Complex.continuous_normSq.comp_continuousOn huc)
  have hB : ContinuousOn (fun t => t^4*Complex.normSq (v t)) (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow 4).mul (Complex.continuous_normSq.comp_continuousOn hv)
  have hAc := Complex.continuous_ofReal.comp_continuousOn hA
  have hBc := Complex.continuous_ofReal.comp_continuousOn hB
  have hiA : IntervalIntegrable (fun t => w*((t^4*Complex.normSq (u t):ℝ):ℂ)) volume 0 1 :=
    (hAc.const_mul w).intervalIntegrable_of_Icc (by norm_num : (0:ℝ) ≤ 1)
  have hiB : IntervalIntegrable (fun t => ((t^4*Complex.normSq (v t):ℝ):ℂ)) volume 0 1 :=
    hBc.intervalIntegrable_of_Icc (by norm_num : (0:ℝ) ≤ 1)
  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => ((t:ℂ)^4*v t)*star (u t))
        (((t^4*Complex.normSq (v t):ℝ):ℂ)-w*((t^4*Complex.normSq (u t):ℝ):ℂ)) t := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    convert (hode t ht').mul (hu t ht').star using 1
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
      ← Complex.mul_conj,← Complex.mul_conj]
    change (t:ℂ)^4*(v t*star (v t))-w*((t:ℂ)^4*(u t*star (u t))) = _
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hiB.sub hiA)
  simp only [hu1,star_zero,mul_zero,Complex.ofReal_zero,zero_pow (by decide : 4≠0),
    zero_mul,sub_self] at he
  rw [intervalIntegral.integral_sub hiB hiA,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at he
  exact (sub_eq_zero.mp he).symm

lemma radial_four_mass_pos (u : ℝ → ℂ) (hu : Continuous u) (hu0 : u 0=1) :
    0<∫ t : ℝ in 0..1, t^4*Complex.normSq (u t) := by
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hu.continuousAt (1/2) (by norm_num)
  let t : ℝ := min (δ/2) (1/2)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have ht1 : t≤1 := (min_le_right _ _).trans (by norm_num)
  have htd : dist t 0<δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hut : u t≠0 := by
    intro he
    have hc := hclose htd
    rw [he,hu0,dist_zero_left,norm_one] at hc
    norm_num at hc
  apply intervalIntegral.integral_pos (by norm_num : (0:ℝ)<1)
  · exact ((continuous_id.pow 4).mul (Complex.continuous_normSq.comp hu)).continuousOn
  · intro t _
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  · exact ⟨t,⟨ht.le,ht1⟩,mul_pos (pow_pos ht 4) (Complex.normSq_pos.mpr hut)⟩

lemma initial_h_zero_real_nonneg (z : ℂ) (hz : H 0 z=0) : z.im=0 ∧ 0≤z.re := by
  let u : ℝ → ℂ := fun t => H 0 (z*(t:ℂ)^2)
  let v : ℝ → ℂ := fun t => 2*z*(t:ℂ)*deriv (H 0) (z*(t:ℂ)^2)
  have hf := H_differentiable 0
  have hf' : Differentiable ℂ (deriv (H 0)) := fun z => (hf.analyticAt z).deriv.differentiableAt
  have hu (t:ℝ) : HasDerivAt u (v t) t := by
    have hd := ((hf (z*(t:ℂ)^2)).hasDerivAt).comp t
      ((Complex.ofRealCLM.hasDerivAt.pow 2).const_mul z)
    convert hd using 1
    · rfl
    · dsimp [v];ring
  have hv : Continuous v := by
    exact ((Complex.continuous_ofReal.const_mul (2*z)).mul
      (hf'.continuous.comp (by fun_prop)))
  have hode (t:ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)^4*v t)
      (-(2*z)*(t:ℂ)^4*u t) t := by
    have ht : HasDerivAt (fun t:ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd := ((hf' (z*(t:ℂ)^2)).hasDerivAt).comp t ((ht.pow 2).const_mul z)
    have he := ((ht.pow 4).mul (((ht.const_mul (2*z)).mul hd)))
    convert he using 1
    · rfl
    · dsimp only [id_eq,u,Function.comp_def,Pi.mul_apply,Pi.pow_apply]
      have heq := initial_h_ode (z*(t:ℂ)^2)
      linear_combination -2*z*(t:ℂ)^4*heq
  have he := radial_four_energy u v (2*z) (fun t _ => hu t) hv.continuousOn
    (fun t _ => hode t) (by simpa [u] using hz)
  have hA := radial_four_mass_pos u (hf.continuous.comp (by fun_prop)) (by simp [u,H_zero,derivX_zero])
  have hB : 0≤∫ t:ℝ in 0..1,t^4*Complex.normSq (v t) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ =>
      mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  norm_num [Complex.mul_im,Complex.mul_re] at him hre
  constructor
  · exact him.resolve_right (ne_of_gt hA)
  · nlinarith

lemma initial_h_zero_real_pos (z:ℂ) (hz:H 0 z=0) : z.im=0 ∧ 0<z.re := by
  have he := initial_h_zero_real_nonneg z hz
  refine ⟨he.1,lt_of_le_of_ne he.2 ?_⟩
  intro hr
  have hz0 : z=0 := by apply Complex.ext <;> simp [he.1,hr.symm]
  rw [hz0,H_zero,derivX_zero] at hz
  exact one_ne_zero hz

lemma initial_h_zero_simple (z:ℂ) (hz:H 0 z=0) : deriv (H 0) z≠0 := by
  intro hd
  have hk : K 0 z=0 := by rw [kernel_differential,hz,hd];ring
  have hz0 : z≠0 := by intro he;simp [he,H_zero,derivX_zero] at hz
  let w := Complex.sqrt (2*z)
  have hw : w^2=2*z := complex_sqrt_sq _
  have hw0 : w≠0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0)] at hw
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) hz0) hw.symm
  have hs : w^2/2=z := by rw [hw];ring
  have hsin := rootKernel_sine w
  change w*K 0 (w^2/2)=Complex.sin w at hsin
  rw [hs,hk,mul_zero] at hsin
  have hcos := initial_h_weighted_sine w
  rw [hs,hz,mul_zero,← hsin,zero_sub] at hcos
  have hc : Complex.cos w=0 := by
    have hm : w*Complex.cos w=0 := by linear_combination (1/3:ℂ)*hcos
    exact (mul_eq_zero.mp hm).resolve_left hw0
  have hp := Complex.sin_sq_add_cos_sq w
  rw [← hsin,hc] at hp
  norm_num at hp

end WP.V5.FoundationsInitialHProof
