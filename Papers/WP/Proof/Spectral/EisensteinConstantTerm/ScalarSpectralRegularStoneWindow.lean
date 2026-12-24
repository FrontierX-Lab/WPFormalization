import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralEnergyMeasure
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ResolventBoundaryParameter
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Stone's boundary recovery on an arbitrary compact window of the
original real spectrum where the two scalar resolvent germs are regular. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Filter Metric Set MeasureTheory
open scoped ComplexConjugate Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.CauchyJump

/-- The finite spectral measure on a regular compact positive-energy
window is the integrated jump of the actual two Stieltjes branches. -/
theorem scalar_spectral_measure_regular_stone_window
    (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℂ→ℂ)
    (hRep : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      F s=∫ t : ℝ, ((t:ℂ)-s*(1-s))⁻¹ ∂ν)
    (φ : ℝ→ℝ) (hφ : UniformContinuous φ) (hK : HasCompactSupport φ)
    (hSupport : ∀ x∈tsupport φ, 1/4<x ∧
      ContinuousAt F (rightLowerBoundaryParameter x 0) ∧
      ContinuousAt F (conj (rightLowerBoundaryParameter x 0))) :
    (∫ x,φ x ∂ν) = ∫ x, φ x *
      ((F (conj (rightLowerBoundaryParameter x 0))-F (rightLowerBoundaryParameter x 0)).im/(2*Real.pi)) := by
  let K := tsupport φ
  have hKC : IsCompact K := hK
  let b (p : ℝ×ℝ) := rightLowerBoundaryParameter p.2 p.1
  have hb : Continuous b := right_lower_boundary_parameter_continuous.comp
    (continuous_snd.prodMk continuous_fst)
  let d (p : ℝ×ℝ) := (F (conj (b p))-F (b p)).im/(2*Real.pi)
  have hdAt (x : ℝ) (hx : x∈K) : ContinuousAt d (0,x) := by
    have hCL : ContinuousAt F (b (0,x)) := (hSupport x hx).2.1
    have hCU : ContinuousAt F (conj (b (0,x))) := (hSupport x hx).2.2
    have hc : Continuous (fun p => conj (b p)) := Complex.continuous_conj.comp hb
    have hD : ContinuousAt (fun p => F (conj (b p))-F (b p)) (0,x) :=
      (hCU.comp_of_eq (x:=(0,x)) hc.continuousAt rfl).sub
        (hCL.comp_of_eq (x:=(0,x)) hb.continuousAt rfl)
    exact ((Complex.continuous_im.continuousAt).comp' hD).div_const _
  have hBAt (x : ℝ) (hx : x∈K) : ContinuousAt (fun x => d (0,x)) x :=
    (hdAt x hx).comp ((continuous_const.prodMk continuous_id).continuousAt)
  have hdC : ContinuousOn (fun x => d (0,x)) K := fun x hx => (hBAt x hx).continuousWithinAt
  obtain ⟨M,hM⟩ := hKC.exists_bound_of_continuousOn hdC
  let B := max 0 M+1
  have hB : 0<B := by dsimp [B]; positivity
  have hLocBound (x : ℝ) (hx : x∈K) : ∀ᶠ p in 𝓝 (0,x), ‖d p‖<B := by
    have h := (hM x hx).trans (le_max_right 0 M)
    exact (hdAt x hx).norm.eventually
      (Iio_mem_nhds (h.trans_lt (lt_add_of_pos_right _ zero_lt_one)))
  have hBound : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x∈K, ‖d (ε,x)‖<B :=
    hKC.eventually_forall_of_forall_eventually hLocBound
  let P (ε x : ℝ) := ∫ y,poissonDensity ε (x-y) ∂ν
  have hRepLoc (x : ℝ) (hx : x∈K) : ∀ᶠ p in 𝓝 (0,x), 0<p.1 → P p.1 p.2=d p := by
    have hL := eventually_nhdsWithin_iff.mp (hRep (b (0,x)))
    have hU := eventually_nhdsWithin_iff.mp (hRep (conj (b (0,x))))
    have hbL := hb.continuousAt (x := (0,x)) |>.eventually hL
    have hbU := (Complex.continuous_conj.continuousAt.comp (hb.continuousAt (x := (0,x)))) |>.eventually hU
    have hX : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,x), 1/4<p.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds (hSupport x hx).1)
    filter_upwards [hX,hbL,hbU] with p hp hpl hpu he
    obtain ⟨hRe,hIm,hZ⟩ := right_lower_boundary_parameter_spec hp he
    have hReL : (b (0,x)).re=1/2 := by
      change (rightLowerBoundaryParameter x 0).re=1/2
      rw [right_lower_boundary_parameter_zero (hSupport x hx).1]
      norm_num [Complex.add_re,Complex.mul_re]
    have hReU : (conj (b (0,x))).re=1/2 := (Complex.conj_re _).trans hReL
    have hAtL : b p ∈ ({b (0,x)} : Set ℂ)ᶜ := by
      intro hn
      have h := congrArg Complex.re (mem_singleton_iff.mp hn)
      exact (ne_of_gt hRe) (h.trans hReL)
    have hAtU : conj (b p) ∈ ({conj (b (0,x))} : Set ℂ)ᶜ := by
      intro hn
      have h := congrArg Complex.re (mem_singleton_iff.mp hn)
      exact (ne_of_gt hRe) ((Complex.conj_re (b p)).symm.trans (h.trans hReU))
    have hCRe : 1/2<(conj (b p)).re := by simpa only [Complex.conj_re] using hRe
    have hCIm : (conj (b p)).im≠0 := by simpa only [Complex.conj_im,neg_ne_zero] using ne_of_gt hIm
    have hz : (b p)*(1-b p)=(p.2:ℂ)-Complex.I*(p.1:ℂ) := hZ
    have hzc : conj (b p)*(1-conj (b p))=(p.2:ℂ)+Complex.I*(p.1:ℂ) := by
      simpa only [map_mul,map_sub,map_one,Complex.conj_ofReal,Complex.conj_I,neg_mul,sub_neg_eq_add]
        using congrArg conj hz
    have eL := hpl hAtL hRe (ne_of_gt hIm)
    have eU := hpu hAtU hCRe hCIm
    rw [hz] at eL
    simp only [Function.comp_apply] at eU
    rw [hzc] at eU
    dsimp only [d]
    rw [eU,eL,diagonal_energy_spectral_measure_jump_eq_poisson ν p.2 p.1 he]
    have hc : 2*Real.pi ≠ 0 := by positivity
    simp only [P,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,
      add_zero,sub_zero,zero_add,one_mul,mul_assoc]
    field_simp [hc,Real.pi_ne_zero]
  have hRepAll : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x∈K, 0<ε → P ε x=d (ε,x) :=
    hKC.eventually_forall_of_forall_eventually hRepLoc
  have hDomInt : Integrable (fun x => B*‖φ x‖) volume :=
    (hφ.continuous.norm.integrable_of_hasCompactSupport hK.norm).const_mul B
  have hMa (ε : ℝ) (he : 0<ε) : AEStronglyMeasurable (P ε) volume := by
    have hpm : Continuous (fun p : ℝ×ℝ => poissonDensity ε (p.1-p.2)) :=
      (poissonDensity_continuous he).comp (continuous_fst.sub continuous_snd)
    exact hpm.aestronglyMeasurable.integral_prod_right'
  have hMeas : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (fun x => φ x*P ε x) volume :=
    Eventually.mono (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε∈Ioi (0:ℝ)) fun ε he =>
      hφ.continuous.aestronglyMeasurable.mul (hMa ε he)
  have hDominates : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume, ‖φ x*P ε x‖≤B*‖φ x‖ := by
    filter_upwards [hBound.filter_mono nhdsWithin_le_nhds,hRepAll.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with ε hBε hPε he
    exact ae_of_all _ fun x => by
      by_cases hx : x∈K
      · rw [hPε x hx he,norm_mul,mul_comm ‖φ x‖]
        exact mul_le_mul_of_nonneg_right (hBε x hx).le (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
  have hLim : ∀ᵐ x ∂volume, Tendsto (fun ε : ℝ => φ x*P ε x) (𝓝[>] (0:ℝ))
      (𝓝 (φ x*d (0,x))) := by
    exact ae_of_all _ fun x => by
      by_cases hx : x∈K
      · have hk : ContinuousAt (fun ε : ℝ => (ε,x)) (0:ℝ) :=
          (continuous_id.prodMk continuous_const).continuousAt
        have hF : ContinuousAt (fun ε => d (ε,x)) (0:ℝ) := (hdAt x hx).comp_of_eq hk rfl
        have h := (tendsto_const_nhds (x := φ x)).mul hF.tendsto
        apply (h.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [hRepAll.filter_mono nhdsWithin_le_nhds,
          (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with ε hε he
        rw [hε x hx he]
      · simpa only [image_eq_zero_of_notMem_tsupport hx,zero_mul] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0))
  have hLimit := tendsto_integral_filter_of_dominated_convergence _ hMeas hDominates hDomInt hLim
  exact tendsto_nhds_unique (scalar_spectral_measure_poisson_inversion ν φ hφ hK) hLimit

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
