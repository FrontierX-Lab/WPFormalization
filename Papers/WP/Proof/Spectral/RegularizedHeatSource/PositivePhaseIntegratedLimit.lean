import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositivePhaseDiscardedLimit

/-! The exact finite-part identity follows after the controlled positive
cusp loss has established absolute integrability of the phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

private theorem signed_tail_tendsto_zero (H : ℝ→ℝ) (osc : ℕ→ℝ→ℝ)
    (hOsc : Tendsto (fun n => ∫ r in (frequencyWindow n)ᶜ,‖H r*osc n r‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r in (frequencyWindow n)ᶜ,H r*osc n r) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hOsc.neg) hOsc
  · exact Eventually.of_forall fun n => by
      have h := norm_integral_le_integral_norm (μ := volume.restrict (frequencyWindow n)ᶜ)
        (f := fun r => H r*osc n r)
      rw [Real.norm_eq_abs] at h
      simpa only [norm_mul,Real.norm_eq_abs] using (neg_le_neg h).trans (neg_abs_le _)
  · exact Eventually.of_forall fun n => by
      have h := norm_integral_le_integral_norm (μ := volume.restrict (frequencyWindow n)ᶜ)
        (f := fun r => H r*osc n r)
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h

/-- A spectral finite-part sequence with sharp cusp controls identifies
its limit with the honest integrals of the original phase and pole term. -/
theorem positive_phase_integrated_limit
    (H S p : ℝ→ℝ) (hH : Continuous H) (hS : Continuous S)
    (hH₀ : ∀ r,0≤H r) (hS₀ : ∀ r,0≤S r) (hHI : Integrable H)
    (hp : Measurable p) (hP : Integrable (fun r => H r*p r))
    (retained discarded osc : ℕ→ℝ→ℝ) (c η k : ℕ→ℝ)
    (hA : ∀ n,Integrable (fun r => H r*retained n r))
    (hA₀ : ∀ n r,0≤retained n r) (hD₀ : ∀ n r,0≤discarded n r)
    (hO : ∀ n,Integrable (fun r => H r*osc n r))
    (hExact : ∀ n r,r≠0 → retained n r+discarded n r=c n+S r+p r+osc n r)
    (hSmall : ∀ n r,r≠0 → r∈frequencyWindow n → discarded n r≤η n*(S r+k n))
    (hη₀ : ∀ n,0≤η n ∧ η n≤1/2) (hK₀ : ∀ n,0≤k n) (hc : ∀ n,0≤c n)
    (hη : Tendsto η atTop (𝓝 0)) (hK : Tendsto (fun n => η n*k n) atTop (𝓝 0))
    (hC : Tendsto (fun n => c n*(∫ r in (frequencyWindow n)ᶜ,H r)) atTop (𝓝 0))
    (hOsc : Tendsto (fun n => ∫ r in (frequencyWindow n)ᶜ,‖H r*osc n r‖) atTop (𝓝 0))
    (F O : ℝ)
    (hF : Tendsto (fun n => (∫ r,H r*retained n r)-c n*(∫ r,H r)) atTop (𝓝 F))
    (hOlim : Tendsto (fun n => ∫ r,H r*osc n r) atTop (𝓝 O)) :
    Integrable (fun r => H r*S r) ∧ F=(∫ r,H r*S r)+(∫ r,H r*p r)+O := by
  have hM (n : ℕ) : MeasurableSet (frequencyWindow n) := measurableSet_Icc
  have hWin : Tendsto (fun n => ∫ r in frequencyWindow n,H r*osc n r) atTop (𝓝 O) := by
    have h := hOlim.sub (signed_tail_tendsto_zero H osc hOsc)
    simpa only [sub_zero] using h.congr (fun n => by
      have hh := integral_add_compl (hM n) (hO n)
      linarith only [hh])
  let M := |F|+|O|+1
  have hM₀ : 0≤M := by dsimp [M]; positivity
  have hSI := positive_phase_integrable_of_cutoff_trace H S p hH hS hH₀ hS₀ hHI hp hP.norm
    retained discarded osc c η k hA hA₀ hO hExact hSmall hη₀ hc M hM₀
    ((hF.eventually (eventually_lt_nhds (show F<M by dsimp [M]; linarith [le_abs_self F,abs_nonneg O]))).mono
      fun _ h => h.le)
    ((hWin.eventually (eventually_gt_nhds (show -M<O by dsimp [M]; linarith [neg_abs_le O,abs_nonneg F]))).mono
      fun _ h => h.le)
    ((hC.eventually (eventually_lt_nhds (show 0<M by dsimp [M]; positivity))).mono fun _ h => h.le)
    ((hK.eventually (eventually_lt_nhds (show 0<M by dsimp [M]; positivity))).mono fun _ h => h.le)
  refine ⟨hSI,?_⟩
  have hB := positive_phase_discarded_tendsto_zero H S p hH₀ hS₀ hHI hSI hP retained discarded osc c η k
    hA hA₀ hD₀ hO hExact hSmall (fun n => (hη₀ n).1) hK₀ hη hK hC hOsc
  have hEq (n : ℕ) : (∫ r,H r*retained n r)-c n*(∫ r,H r)=
      (∫ r,H r*S r)+(∫ r,H r*p r)+(∫ r,H r*osc n r)-(∫ r,H r*discarded n r) := by
    let G := (((fun r => c n*H r) + fun r => H r*S r) + fun r => H r*p r) + fun r => H r*osc n r
    have hGI : Integrable G := (((hHI.const_mul (c n)).add hSI).add hP).add (hO n)
    have hD : Integrable (fun r => H r*discarded n r) := by
      apply (hGI.sub (hA n)).congr
      filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ)] with r hr
      change c n*H r+H r*S r+H r*p r+H r*osc n r-H r*retained n r=H r*discarded n r
      linear_combination (norm := ring_nf) -(H r)*hExact n r hr
    have hEq : (fun r => H r*retained n r)+(fun r => H r*discarded n r)=ᵐ[volume] G := by
      filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ)] with r hr
      change H r*retained n r+H r*discarded n r=c n*H r+H r*S r+H r*p r+H r*osc n r
      linear_combination (norm := ring_nf) H r*hExact n r hr
    have h := integral_congr_ae hEq
    change (∫ r,H r*retained n r+H r*discarded n r)=
      ∫ r,c n*H r+H r*S r+H r*p r+H r*osc n r at h
    have hcH := hHI.const_mul (c n)
    have h1 : (∫ r,c n*H r+H r*S r+H r*p r+H r*osc n r)=
        (∫ r,c n*H r+H r*S r+H r*p r)+(∫ r,H r*osc n r) :=
      integral_add ((hcH.add hSI).add hP) (hO n)
    have h2 : (∫ r,c n*H r+H r*S r+H r*p r)=
        (∫ r,c n*H r+H r*S r)+(∫ r,H r*p r) := integral_add (hcH.add hSI) hP
    have h3 : (∫ r,c n*H r+H r*S r)=(∫ r,c n*H r)+(∫ r,H r*S r) := integral_add hcH hSI
    rw [integral_add (hA n) hD,h1,h2,h3,integral_const_mul] at h
    linarith only [h]
  have h := ((tendsto_const_nhds (x := (∫ r,H r*S r)+(∫ r,H r*p r))).add hOlim).sub hB
  apply tendsto_nhds_unique hF
  rw [←sub_zero ((∫ r,H r*S r)+(∫ r,H r*p r)+O)]
  exact h.congr fun n => (hEq n).symm

end WP.V5.Stage1.RegularizedHeat
