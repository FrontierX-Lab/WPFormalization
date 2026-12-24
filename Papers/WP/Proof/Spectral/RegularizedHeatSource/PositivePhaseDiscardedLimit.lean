import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositivePhaseCutoffLimit

/-! The true discarded high cusp norm vanishes after weighting by any
positive compact Fourier test with integrable phase density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- An integrable real function has vanishing integral outside the
growing symmetric frequency windows. -/
theorem integral_frequencyWindow_compl_tendsto_zero {f : ℝ→ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ r in (frequencyWindow n)ᶜ,f r) atTop (𝓝 0) := by
  have hW (n : ℕ) : MeasurableSet (frequencyWindow n) := measurableSet_Icc
  have he : (fun n : ℕ => ∫ r in (frequencyWindow n)ᶜ,f r)=
      (fun n => ∫ r,((frequencyWindow n)ᶜ).indicator f r) :=
    funext fun n => (integral_indicator (hW n).compl).symm
  rw [he,←integral_zero ℝ ℝ (μ := (volume : Measure ℝ))]
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r‖)
  · exact Eventually.of_forall fun n => hf.aestronglyMeasurable.indicator (hW n).compl
  · exact Eventually.of_forall fun n => ae_of_all _ fun r => by
      by_cases hr : r∈(frequencyWindow n)ᶜ <;> simp [hr]
  · exact hf.norm
  · apply ae_of_all
    intro r
    obtain ⟨N,hN⟩ := exists_nat_ge |r|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNr : (N:ℝ)≤n := by exact_mod_cast hn
    have hr : r∈frequencyWindow n := abs_le.mp (hN.trans (hNr.trans (by linarith)))
    simp [hr]

/-- The full high cusp loss goes to zero. On the growing window its
explicit relative estimate applies, and the integrable tails bound the
complement without omitting the original oscillatory term. -/
theorem positive_phase_discarded_tendsto_zero
    (H S p : ℝ→ℝ) (hH₀ : ∀ r,0≤H r) (hS₀ : ∀ r,0≤S r)
    (hH : Integrable H) (hHS : Integrable (fun r => H r*S r))
    (hP : Integrable (fun r => H r*p r))
    (retained discarded osc : ℕ→ℝ→ℝ) (c η k : ℕ→ℝ)
    (hA : ∀ n,Integrable (fun r => H r*retained n r))
    (hA₀ : ∀ n r,0≤retained n r) (hD₀ : ∀ n r,0≤discarded n r)
    (hO : ∀ n,Integrable (fun r => H r*osc n r))
    (hExact : ∀ n r,r≠0 → retained n r+discarded n r=c n+S r+p r+osc n r)
    (hSmall : ∀ n r,r≠0 → r∈frequencyWindow n → discarded n r≤η n*(S r+k n))
    (hη₀ : ∀ n,0≤η n) (hK₀ : ∀ n,0≤k n)
    (hη : Tendsto η atTop (𝓝 0))
    (hK : Tendsto (fun n => η n*k n) atTop (𝓝 0))
    (hC : Tendsto (fun n => c n*(∫ r in (frequencyWindow n)ᶜ,H r)) atTop (𝓝 0))
    (hOsc : Tendsto (fun n => ∫ r in (frequencyWindow n)ᶜ,‖H r*osc n r‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r,H r*discarded n r) atTop (𝓝 0) := by
  have hB (n : ℕ) : Integrable (fun r => H r*discarded n r) := by
    apply ((((hH.const_mul (c n)).add hHS).add hP).add (hO n)).sub (hA n) |>.congr
    filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ)] with r hr
    have h := hExact n r hr
    change c n*H r+H r*S r+H r*p r+H r*osc n r-H r*retained n r=H r*discarded n r
    linear_combination (norm := ring_nf) -(H r)*h
  let h (n : ℕ) : ℝ := η n*(∫ r,H r*S r)+(η n*k n)*(∫ r,H r)+
    c n*(∫ r in (frequencyWindow n)ᶜ,H r)+
    (∫ r in (frequencyWindow n)ᶜ,H r*S r)+
    (∫ r in (frequencyWindow n)ᶜ,‖H r*p r‖)+
    ∫ r in (frequencyWindow n)ᶜ,‖H r*osc n r‖
  have hLim : Tendsto h atTop (𝓝 0) := by
    have hlim := (((((hη.mul_const (∫ r,H r*S r)).add (hK.mul_const (∫ r,H r))).add hC).add
      (integral_frequencyWindow_compl_tendsto_zero hHS)).add
      (integral_frequencyWindow_compl_tendsto_zero hP.norm)).add hOsc
    simpa only [zero_mul,zero_add,h] using hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · exact Eventually.of_forall fun n => integral_nonneg fun r => mul_nonneg (hH₀ r) (hD₀ n r)
  · exact Eventually.of_forall fun n => by
      let W := frequencyWindow n
      have hW : MeasurableSet W := measurableSet_Icc
      have hInner : (∫ r in W,H r*discarded n r)≤
          η n*(∫ r,H r*S r)+(η n*k n)*(∫ r,H r) := by
        have hh := integral_mono_ae (hB n).integrableOn
          ((hHS.integrableOn.const_mul _).add (hH.integrableOn.const_mul _)) (by
          filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0:ℝ))]
            with r hr hr₀
          have h := mul_le_mul_of_nonneg_left (hSmall n r hr₀ hr) (hH₀ r)
          change H r*discarded n r≤η n*(H r*S r)+(η n*k n)*H r
          linear_combination (norm := ring_nf) h
          exact le_rfl)
        have hi : (∫ r in W,((fun x => η n*(H x*S x))+fun x => (η n*k n)*H x) r)=
            η n*(∫ r in W,H r*S r)+(η n*k n)*(∫ r in W,H r) := by
          rw [show (∫ r in W,((fun x => η n*(H x*S x))+fun x => (η n*k n)*H x) r)=
              (∫ r in W,η n*(H r*S r))+(∫ r in W,(η n*k n)*H r) from
            integral_add (hHS.integrableOn.const_mul _) (hH.integrableOn.const_mul _),
            integral_const_mul,integral_const_mul]
        rw [hi] at hh
        exact hh.trans (add_le_add
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral hHS
            (ae_of_all _ fun r => mul_nonneg (hH₀ r) (hS₀ r))) (hη₀ n))
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral hH (ae_of_all _ hH₀))
            (mul_nonneg (hη₀ n) (hK₀ n))))
      have hOuter : (∫ r in Wᶜ,H r*discarded n r)≤
          c n*(∫ r in Wᶜ,H r)+(∫ r in Wᶜ,H r*S r)+
            (∫ r in Wᶜ,‖H r*p r‖)+ ∫ r in Wᶜ,‖H r*osc n r‖ := by
        have hC' : IntegrableOn (fun r => c n*H r) Wᶜ := hH.integrableOn.const_mul _
        have hHS' := hHS.integrableOn (s := Wᶜ)
        have hP' := hP.norm.integrableOn (s := Wᶜ)
        have hO' := (hO n).norm.integrableOn (s := Wᶜ)
        have hh : (∫ r in Wᶜ,H r*discarded n r)≤
            ∫ r in Wᶜ,c n*H r+H r*S r+‖H r*p r‖+‖H r*osc n r‖ := by
          apply integral_mono_ae ((hB n).integrableOn (s := Wᶜ)) (((hC'.add hHS').add hP').add hO')
          filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0:ℝ))] with r hr
          have h := hExact n r hr
          change H r*discarded n r≤c n*H r+H r*S r+‖H r*p r‖+‖H r*osc n r‖
          rw [Real.norm_eq_abs,Real.norm_eq_abs]
          have he := congrArg (fun x : ℝ => H r*x) h
          have hp := le_abs_self (H r*p r)
          have ho := le_abs_self (H r*osc n r)
          have ha := mul_nonneg (hH₀ r) (hA₀ n r)
          nlinarith only [he,ha,hp,ho]
        have hE₁ : (∫ r in Wᶜ,c n*H r+H r*S r+‖H r*p r‖+‖H r*osc n r‖)=
            (∫ r in Wᶜ,c n*H r+H r*S r+‖H r*p r‖)+(∫ r in Wᶜ,‖H r*osc n r‖) :=
          integral_add ((hC'.add hHS').add hP') hO'
        have hE₂ : (∫ r in Wᶜ,c n*H r+H r*S r+‖H r*p r‖)=
            (∫ r in Wᶜ,c n*H r+H r*S r)+(∫ r in Wᶜ,‖H r*p r‖) :=
          integral_add (hC'.add hHS') hP'
        have hE₃ : (∫ r in Wᶜ,c n*H r+H r*S r)=
            (∫ r in Wᶜ,c n*H r)+(∫ r in Wᶜ,H r*S r) := integral_add hC' hHS'
        rw [hE₁,hE₂,hE₃,integral_const_mul] at hh
        exact hh
      rw [←integral_add_compl hW (hB n)]
      dsimp only [h]
      linarith only [hInner,hOuter]

end WP.V5.Stage1.RegularizedHeat
