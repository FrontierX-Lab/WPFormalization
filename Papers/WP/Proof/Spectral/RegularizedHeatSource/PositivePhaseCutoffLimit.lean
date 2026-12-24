import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absorb the controlled discarded cusp norm in the original nonnegative
phase integral on growing frequency windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat

def frequencyWindow (n : ℕ) : Set ℝ := Icc (-((n:ℝ)+1)) ((n:ℝ)+1)

private theorem frequencyWindow_exhausts : (⋃ n,frequencyWindow n)=univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  exact ⟨n,abs_le.mp (hn.trans (by linarith))⟩

private theorem frequencyWindow_monotone : Monotone frequencyWindow := by
  intro m n h x hx
  have hmn : (m:ℝ)+1≤(n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ h
  exact ⟨(neg_le_neg hmn).trans hx.1,hx.2.trans hmn⟩

private theorem integrable_of_frequencyWindow_bound
    (f : ℝ→ℝ) (hf : Continuous f) (h₀ : ∀ r,0≤f r)
    (C : ℝ) (hC : ∀ᶠ n : ℕ in atTop,(∫ r in frequencyWindow n,f r)≤C) :
    Integrable f := by
  have hM (n : ℕ) : MeasurableSet (frequencyWindow n) := measurableSet_Icc
  have hI (n : ℕ) : IntegrableOn f (frequencyWindow n) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  have hB (n : ℕ) : (∫ r in frequencyWindow n,f r)≤C := by
    have hm := frequencyWindow_monotone (le_max_left n N)
    exact (setIntegral_mono_set (hI (max n N)) (ae_of_all _ h₀) (ae_of_all _ hm)).trans
      (hN (max n N) (le_max_right n N))
  refine ⟨hf.aestronglyMeasurable,?_⟩
  change ∫⁻ x,‖f x‖ₑ<⊤
  simp_rw [←ofReal_norm,Real.norm_of_nonneg (h₀ _)]
  rw [←Measure.restrict_univ (μ := (volume : Measure ℝ)),←frequencyWindow_exhausts,
    setLIntegral_iUnion_of_directed _ frequencyWindow_monotone.directed_le]
  refine lt_of_le_of_lt (iSup_le (fun n => ?_)) (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top)
  rw [←ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ h₀)]
  exact ENNReal.ofReal_le_ofReal (hB n)

/-- The discarded high-cusp mass is small compared with the sharp norm
on a growing frequency window. This estimate gives absolute weighted
phase integrability before one takes any infinite-height limit. -/
theorem positive_phase_integrable_of_cutoff_trace
    (H S p : ℝ→ℝ) (hH : Continuous H) (hS : Continuous S)
    (hH₀ : ∀ r,0≤H r) (hS₀ : ∀ r,0≤S r) (hHI : Integrable H)
    (hp : Measurable p) (hP : Integrable (fun r => ‖H r*p r‖))
    (retained discarded osc : ℕ→ℝ→ℝ) (c η k : ℕ→ℝ)
    (hA : ∀ n,Integrable (fun r => H r*retained n r))
    (hA₀ : ∀ n r,0≤retained n r)
    (hO : ∀ n,Integrable (fun r => H r*osc n r))
    (hExact : ∀ n r,r≠0 → retained n r+discarded n r=c n+S r+p r+osc n r)
    (hSmall : ∀ n r,r≠0 → r∈frequencyWindow n → discarded n r≤η n*(S r+k n))
    (hη : ∀ n,0≤η n ∧ η n≤1/2) (hc : ∀ n,0≤c n)
    (M : ℝ) (hM : 0≤M)
    (hCutBound : ∀ᶠ n : ℕ in atTop,
      (∫ r,H r*retained n r)-c n*(∫ r,H r)≤M)
    (hHO : ∀ᶠ n : ℕ in atTop, ∫ r in frequencyWindow n,H r*osc n r ≥ -M)
    (hCdrift : ∀ᶠ n : ℕ in atTop, c n*(∫ r in (frequencyWindow n)ᶜ,H r)≤M)
    (hKdrift : ∀ᶠ n : ℕ in atTop, η n*k n≤M) :
    Integrable (fun r => H r*S r) := by
  apply integrable_of_frequencyWindow_bound (fun r => H r*S r) (hH.mul hS)
    (fun r => mul_nonneg (hH₀ r) (hS₀ r))
    (2*(3*M+(∫ r,‖H r*p r‖)+M*(∫ r,H r)))
  filter_upwards [hCutBound,hHO,hCdrift,hKdrift] with n hCB hOB hCdr hKD
  let W := frequencyWindow n
  have hW : MeasurableSet W := measurableSet_Icc
  have hHS : IntegrableOn (fun r => H r*S r) W :=
    (hH.mul hS).continuousOn.integrableOn_compact isCompact_Icc
  have hPI : Integrable (fun r => H r*p r) := by
    exact (integrable_norm_iff (hH.measurable.mul hp).aestronglyMeasurable).mp hP
  have hI : (1-η n)*(∫ r in W,H r*S r) ≤
      (∫ r in W,H r*retained n r)-c n*(∫ r in W,H r)-
        (∫ r in W,H r*p r)-(∫ r in W,H r*osc n r)+
        (η n*k n)*(∫ r in W,H r) := by
    let F := (((fun r => H r*retained n r) - fun r => c n*H r) -
      fun r => H r*p r) - fun r => H r*osc n r
    let G := F + fun r => (η n*k n)*H r
    have hAH : IntegrableOn (fun r => H r*retained n r) W := (hA n).integrableOn
    have hCH : IntegrableOn (fun r => c n*H r) W := hHI.integrableOn.const_mul _
    have hPH := hPI.integrableOn (s := W)
    have hOH := (hO n).integrableOn (s := W)
    have hKH : IntegrableOn (fun r => (η n*k n)*H r) W := hHI.integrableOn.const_mul _
    have hF : IntegrableOn F W := ((hAH.sub hCH).sub hPH).sub hOH
    suffices he : (∫ r in W,(1-η n)*(H r*S r))≤∫ r in W,G r by
      have hGI : (∫ r in W,G r)=(∫ r in W,F r)+∫ r in W,(η n*k n)*H r :=
        integral_add hF hKH
      have hFI : (∫ r in W,F r)=(∫ r in W,H r*retained n r-c n*H r-H r*p r)-
          ∫ r in W,H r*osc n r := integral_sub ((hAH.sub hCH).sub hPH) hOH
      have hLP : (∫ r in W,H r*retained n r-c n*H r-H r*p r)=
          (∫ r in W,H r*retained n r-c n*H r)-∫ r in W,H r*p r :=
        integral_sub (hAH.sub hCH) hPH
      have hLC : (∫ r in W,H r*retained n r-c n*H r)=
          (∫ r in W,H r*retained n r)-∫ r in W,c n*H r := integral_sub hAH hCH
      rw [integral_const_mul,hGI,hFI,hLP,hLC,integral_const_mul,integral_const_mul] at he
      exact he
    apply integral_mono_ae (hHS.const_mul _) ((((hA n).integrableOn.sub
      (hHI.integrableOn.const_mul _)).sub hPI.integrableOn).sub (hO n).integrableOn |>.add
      (hHI.integrableOn.const_mul _))
    filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0:ℝ))]
      with r hR hr
    have h := hExact n r hr
    have hT := mul_le_mul_of_nonneg_left (hSmall n r hr hR) (hH₀ r)
    change (1-η n)*(H r*S r) ≤
      H r*retained n r-c n*H r-H r*p r-H r*osc n r+(η n*k n)*H r
    linear_combination (norm := ring_nf) -(H r)*h + hT
    exact le_rfl
  have hRet : (∫ r in W,H r*retained n r)≤∫ r,H r*retained n r :=
    setIntegral_le_integral (hA n) (ae_of_all _ fun r => mul_nonneg (hH₀ r) (hA₀ n r))
  have hHSplit := integral_add_compl hW hHI
  have hCW := congrArg (fun x : ℝ => c n*x) hHSplit
  rw [mul_add] at hCW
  have hPH : -(∫ r in W,H r*p r)≤∫ r,‖H r*p r‖ := by
    exact (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans
      (setIntegral_le_integral hP (ae_of_all _ fun r => abs_nonneg (H r*p r))))
  have hHr : (∫ r in W,H r)≤∫ r,H r :=
    setIntegral_le_integral hHI (ae_of_all _ hH₀)
  have hDr : (η n*k n)*(∫ r in W,H r)≤M*(∫ r,H r) :=
    mul_le_mul hKD hHr (integral_nonneg hH₀) hM
  have hMain : (1/2 : ℝ)*(∫ r in W,H r*S r) ≤ (1-η n)*(∫ r in W,H r*S r) :=
    mul_le_mul_of_nonneg_right (by linarith [(hη n).2])
      (integral_nonneg (fun r => mul_nonneg (hH₀ r) (hS₀ r)))
  linarith only [hMain,hI,hRet,hCW,hCB,hCdr,hOB,hPH,hDr]

end WP.V5.Stage1.RegularizedHeat
