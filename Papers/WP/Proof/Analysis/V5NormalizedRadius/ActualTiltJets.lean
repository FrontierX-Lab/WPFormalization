import Papers.WP.Proof.Analysis.V5NormalizedRadius.LogAmplitudeGerms
import Papers.WP.Proof.Analysis.RealAnalyticTrace
import Papers.WP.Proof.Analysis.EulerExponentialJets
import Papers.WP.Proof.Volumes.CriticalModelTrace

/-! The separate holomorphic disk functions have exactly the Euler jets of the
actual physical functions. All identifications are obtained from their real
traces and analytic uniqueness, rather than postulated as coefficient data. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma exists_logB_interior_complex_germ (p : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B (x:ℂ) ∧
      (fun t : ℝ => B (t:ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => (Real.log (extractionB p t):ℂ)) := by
  obtain ⟨U,V,hU,hV,_,_,htrace⟩ := exists_log_primitive_complex_germs x ⟨hx.1.le,hx.2⟩
  let B : ℂ → ℂ := fun z => ((p:ℂ)/2)*U z+(1/2:ℂ)*V z
  refine ⟨B,(analyticAt_const.mul hU).add (analyticAt_const.mul hV),?_⟩
  filter_upwards [htrace,isOpen_Ioo.mem_nhds hx] with t ht hti
  obtain ⟨hUt,hVt⟩ := ht ⟨hti.1.le,hti.2⟩
  dsimp only [B]
  rw [hUt,hVt,log_amplitude_affine p t ⟨hti.1.le,hti.2⟩]
  push_cast
  rfl

lemma actual_tilt_germ (f : ℂ → ℂ) (g : ℝ → ℝ) (x D : ℝ) (H : ℂ → ℂ)
    (hf : AnalyticAt ℂ f (x:ℂ)) (hH : AnalyticAt ℂ H 0)
    (hfr : (fun t : ℝ => f (t:ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => (g t:ℂ)))
    (hHr : ∀ᶠ s : ℝ in 𝓝 0, H (s:ℂ)=((g (x*Real.exp s)-g x-D*s:ℝ):ℂ)) :
    H =ᶠ[𝓝 (0:ℂ)] (fun z : ℂ => f ((x:ℂ)*Complex.exp z)-f (x:ℂ)-(D:ℂ)*z) := by
  have harg : AnalyticAt ℂ (fun z : ℂ => (x:ℂ)*Complex.exp z) 0 := by fun_prop
  have hG : AnalyticAt ℂ (fun z : ℂ => f ((x:ℂ)*Complex.exp z)-f (x:ℂ)-(D:ℂ)*z) 0 :=
    ((hf.comp_of_eq harg (by simp)).sub analyticAt_const).sub (analyticAt_const.mul analyticAt_id)
  apply complex_germ_identity_of_real_right _ _ hH hG
  have ht : Tendsto (fun s : ℝ => x*Real.exp s) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun s : ℝ => x*Real.exp s) 0 by fun_prop).tendsto
  have hfx : f (x:ℂ)=(g x:ℂ) := hfr.self_of_nhds
  filter_upwards [hHr,ht.eventually hfr] with s hHs hfs _
  rw [hHs,←Complex.ofReal_exp,←Complex.ofReal_mul,hfs,hfx]
  push_cast
  rfl

lemma actual_tilt_coefficients (f : ℂ → ℂ) (g : ℝ → ℝ) (x D : ℝ) (H : ℂ → ℂ)
    (hf : AnalyticAt ℂ f (x:ℂ)) (hH : AnalyticAt ℂ H 0)
    (hfr : (fun t : ℝ => f (t:ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => (g t:ℂ)))
    (hHr : ∀ᶠ s : ℝ in 𝓝 0, H (s:ℂ)=((g (x*Real.exp s)-g x-D*s:ℝ):ℂ)) (m : ℕ) :
    WP.coeff H m=((((euler^[m]) g) x:ℝ):ℂ)/(m.factorial:ℂ)-
      (if m=0 then (g x:ℂ) else 0)-(if m=1 then (D:ℂ) else 0) := by
  have he := actual_tilt_germ f g x D H hf hH hfr hHr
  have htilt : AnalyticAt ℂ (fun z : ℂ => f ((x:ℂ)*Complex.exp z)) 0 :=
    hf.comp_of_eq (by fun_prop) (by simp)
  have ht := congrArg (PowerSeries.coeff m) (taylor_sub
    (f:=fun z : ℂ => f ((x:ℂ)*Complex.exp z)-f (x:ℂ))
    (g:=fun z : ℂ => (D:ℂ)*z)
    (htilt.sub (analyticAt_const (v:=f (x:ℂ))))
    ((analyticAt_const (v:=(D:ℂ))).mul (analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) 0)))
  have ht' := congrArg (PowerSeries.coeff m) (taylor_sub htilt (analyticAt_const (v:=f (x:ℂ))))
  simp only [taylor_coeff,map_sub] at ht
  have hlin := congrArg (PowerSeries.coeff m) (taylor_const_mul (D:ℂ) (fun z : ℂ => z))
  rw [taylor_id] at hlin
  simp only [taylor_coeff,PowerSeries.coeff_C_mul,PowerSeries.coeff_X] at hlin
  simp only [taylor_coeff,map_sub,taylor_const,PowerSeries.coeff_C] at ht'
  rw [coeff_congr_of_eventuallyEq _ _ he m,ht,ht',hlin]
  have htiltjet := coeff_exponential_tilt_real_jets f g x 1 hf
    (analyticAt_real_of_complex_trace f g x hf hfr) hfr m
  simp only [one_pow,one_mul] at htiltjet
  have hj : WP.coeff (fun z : ℂ => f ((x:ℂ)*Complex.exp z)) m=
      ((((euler^[m]) g) x:ℝ):ℂ)/(m.factorial:ℂ) := by simpa only [one_mul] using htiltjet
  rw [hj]
  have hfx : f (x:ℂ)=(g x:ℂ) := hfr.self_of_nhds
  simp only [hfx,mul_ite,mul_one,mul_zero]

lemma actual_phase_amplitude_jets (p : ℕ) (x ρ : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hρ : 0 < ρ) (φ ψ : ℂ → ℂ) (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0)
    (htrace : ∀ s : ℝ, |s| ≤ ρ →
      φ s=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
      ψ s=((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ)) :
    WP.coeff φ 0=0 ∧ WP.coeff φ 1=0 ∧ WP.coeff ψ 0=0 ∧
    (∀ m : ℕ, 2 ≤ m → WP.coeff φ m=((((euler^[m]) extractionS) x:ℝ):ℂ)/(m.factorial:ℂ)) ∧
    (∀ m : ℕ, 1 ≤ m → WP.coeff ψ m=((((euler^[m]) (fun t => Real.log (extractionB p t))) x:ℝ):ℂ)/(m.factorial:ℂ)) := by
  obtain ⟨S,hS,_,_,hSr⟩ := exists_extractionS_interior_complex_germ x hx
  obtain ⟨B,hB,hBr⟩ := exists_logB_interior_complex_germ p x hx
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ ρ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with s hs
    exact (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hs : |s| < ρ).le
  have hφr : ∀ᶠ s : ℝ in 𝓝 0, φ (s:ℂ)=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) := by
    filter_upwards [hnear] with s hs;exact (htrace s hs).1
  have hψr : ∀ᶠ s : ℝ in 𝓝 0, ψ (s:ℂ)=((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x)-0*s:ℝ):ℂ) := by
    filter_upwards [hnear] with s hs;simpa only [zero_mul,sub_zero] using (htrace s hs).2
  have hφj := actual_tilt_coefficients S extractionS x (Psi x) φ hS hφ hSr hφr
  have hψj := actual_tilt_coefficients B (fun t => Real.log (extractionB p t)) x 0 ψ hB hψ hBr hψr
  refine ⟨by simpa using hφj 0,?_,by simpa using hψj 0,?_,?_⟩
  · have he := hφj 1
    simp only [Function.iterate_one,Nat.factorial_one,Nat.cast_one,div_one,ite_eq_right (by omega : (1:ℕ)≠0),sub_zero] at he
    have hE : euler extractionS x=Psi x := extractionS_euler_eq_Psi x hx
    simpa only [hE,ite_true,sub_self] using he
  · intro m hm
    simpa only [ite_eq_right (by omega : m≠0),ite_eq_right (by omega : m≠1),sub_zero] using hφj m
  · intro m hm
    simpa only [ite_eq_right (by omega : m≠0),Complex.ofReal_zero,ite_self,sub_zero] using hψj m

end WP.V5.Stage1.NormalizedRadius
