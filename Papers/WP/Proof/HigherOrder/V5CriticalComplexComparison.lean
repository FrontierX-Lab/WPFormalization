import Papers.WP.Proof.HigherOrder.V5CriticalComparisonData
import Papers.WP.Proof.HigherOrder.V5CriticalMorseDomain
import Papers.WP.Proof.HigherOrder.V5SlitGevreyWindow
import Papers.WP.Proof.Volumes.CriticalTrueComparison
import Papers.WP.Proof.Volumes.CriticalModelFourierLocal

/-! The same actual critical finite model is compared to the true marked
generating function on a sqrt(h) window by the original slit theorem. The
linear-exponential real marked-model estimate is the sole asymptotic source
input; the complex comparison is proved, and actual Fourier integrability
holds on every smaller fixed spatial cap. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis.V5
lemma critical_centered_complex_comparison_gevrey_one
    (d:CriticalGaussianCoordinateData)(P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)
    (hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)):
    ∃(Q:ℂ→ℂ)(R D E:ℝ),AnalyticAt ℂ Q 0 ∧ Q 0=1 ∧
      (∀ᶠδ:ℝ in 𝓝 0,0<δ→Q (δ:ℂ)=(WP.Theta (y₀-δ):ℂ)) ∧
      0<R ∧ R<y₀ ∧ 0<D ∧ 0<E ∧ ∀δ∈Ioo (0:ℝ) R,∀g k J:ℕ,Stable g p→
      0<(complexity g p:ℝ)→(k:ℝ)=(complexity g p:ℝ)*Psi (XR (y₀-δ))→
      B*((J:ℝ)+1)/(complexity g p:ℝ)≤1/2→
      (∀Y∈Icc (0:ℝ) y₀,1/2≤‖HigherOrder.finiteMarkedFactor L (complexity g p:ℝ) J (Y:ℂ)‖)→
      ∀ε:ℝ,0<ε→ε≤1/2→
      (∀Y∈Ico (0:ℝ) y₀,
        |(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
          HigherOrder.realFiniteMarkedFactor P p (complexity g p:ℝ) J Y-1|≤ε)→
      ∀r:ℝ,0<r→16*r<R*Real.sqrt (complexity g p:ℝ)→∀w:ℂ,‖w‖≤3*r/2→
      let x:ℝ:=XR (y₀-δ)
      let σ:ℝ:=Real.sqrt ((complexity g p:ℝ)*euler Psi x)
      ‖centeredMarkedGenerating P g p k x σ w-
        d.centeredFiniteMarkedModel Q p L (complexity g p:ℝ) J (δ:ℂ) w‖≤
          4*Real.sqrt ε*(D*Real.exp (E*(16*r)^2)):=by
  obtain ⟨Q,Rm,D,E,hQa,hQ0,hQphys,hRm,hD,hE,hmodel⟩:=
    critical_centered_finite_model_uniform_gevrey_one_bound d p Ω L C B hΩ (hcover y₀ ⟨y₀_pos.le,le_rfl⟩) hC hB hLa hLb
  obtain ⟨Rr,hRr,hRry,hreal⟩:=d.actual_centered_real_comparison P p hp Q L hQphys (fun Y hY j=>hLr j Y hY)
  obtain ⟨Rl,Cl,hRl,hRly,hCl,hlens⟩:=d.standardized_lens_and_phase_bound P
  let R:ℝ:=min Rm (min Rr Rl)
  have hR:0<R:=lt_min hRm (lt_min hRr hRl)
  have hRm':R≤Rm:=min_le_left _ _
  have hRr':R≤Rr:=(min_le_right _ _).trans (min_le_left _ _)
  have hRl':R≤Rl:=(min_le_right _ _).trans (min_le_right _ _)
  have hRy:R<y₀:=hRl'.trans_lt hRly
  refine ⟨Q,R,D,E,hQa,hQ0,hQphys,hR,hRy,hD,hE,?_⟩
  intro δ hδ g k J hs hh hk hbudget hPnorm ε hε hεhalf hrel r hr h16 w hw
  dsimp only
  let h:ℝ:=complexity g p
  let x:ℝ:=XR (y₀-δ)
  let σ:ℝ:=Real.sqrt (h*euler Psi x)
  let F:ℂ→ℂ:=centeredMarkedGenerating P g p k x σ
  let M:ℂ→ℂ:=d.centeredFiniteMarkedModel Q p L h J (δ:ℂ)
  have hsqrt:0<Real.sqrt h:=Real.sqrt_pos.mpr hh
  have hδnorm:‖(δ:ℂ)‖<R:=by rw[Complex.norm_of_nonneg hδ.1.le];exact hδ.2
  have hY:y₀-δ∈Ico (0:ℝ) y₀:=⟨by linarith[hδ.2],by linarith[hδ.1]⟩
  have hxc:x∈Ico (0:ℝ) xCritical:=by
    exact ⟨XR_nonneg_interior _ hY,XR_strictMonoOn hY.2.le (show y₀∈Iic y₀ from Set.mem_Iic.mpr le_rfl) hY.2⟩
  have hfinite(Y:ℝ)(hYi:Y∈Icc (0:ℝ) y₀):
      HigherOrder.finiteMarkedFactor L h J (Y:ℂ)=
        (HigherOrder.realFiniteMarkedFactor P p h J Y:ℂ):=by
    unfold HigherOrder.finiteMarkedFactor HigherOrder.realFiniteMarkedFactor
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw[hLr j Y hYi]
  have hP:∀Y∈Icc (0:ℝ) y₀,HigherOrder.realFiniteMarkedFactor P p h J Y≠0:=by
    intro Y hYi hzero
    have hn:=hPnorm Y hYi
    rw[hfinite Y hYi,hzero,Complex.ofReal_zero,norm_zero] at hn
    norm_num at hn
  have hMdata:=hmodel (δ:ℂ) (hδnorm.trans_le hRm') h hh J hbudget (by simpa only[Complex.ofReal_sub] using hPnorm _ ⟨hY.1,hY.2.le⟩)
  have h16m:16*r≤Rm*Real.sqrt h:=h16.le.trans (mul_le_mul_of_nonneg_right hRm' hsqrt.le)
  have hMa:AnalyticOnNhd ℂ M (Metric.ball 0 (16*r)):=hMdata.1.mono (Metric.ball_subset_ball h16m)
  have htilt(z:ℂ)(hz:‖z‖<16*r):x*Real.exp (z.re/σ)<xCritical:=by
    have hzR:‖z‖<Rl*Real.sqrt h:=hz.trans_le (h16.le.trans (mul_le_mul_of_nonneg_right hRl' hsqrt.le))
    have ht:=hlens δ ⟨hδ.1,hδ.2.trans_le hRl'⟩ h hh z hzR
    dsimp only at ht
    have hn:‖(x:ℂ)*Complex.exp (z/(σ:ℂ))‖=x*Real.exp (z.re/σ):=by
      rw[norm_mul,Complex.norm_of_nonneg hxc.1,Complex.norm_exp,Complex.div_ofReal_re]
    have htx:‖(x:ℂ)*Complex.exp (z/(σ:ℂ))‖<xCritical:=ht.1
    rw[hn] at htx
    exact htx
  have hFa:AnalyticOnNhd ℂ F (Metric.ball 0 (16*r)):=
    centeredMarkedGenerating_analytic_disk P g p k x σ (16*r) hxc.1 htilt
  have hMb:∀z:ℂ,‖z‖<16*r→‖M z‖≤D*Real.exp (E*(16*r)^2):=by
    intro z hz
    have hb:=hMdata.2 z (hz.trans_le h16m)
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le 2) hE.le
  have hpos:∀z:ℂ,‖z‖<16*r→‖F z‖≤‖F (z.re:ℂ)‖:=by
    intro z hz
    exact centeredMarkedGenerating_norm_domination P g p k hp hs x σ hxc z
      ⟨mul_nonneg hxc.1 (Real.exp_pos _).le,htilt z hz⟩
  obtain ⟨e0,he0,hrealtrace⟩:=show ∃e0:ℂ,‖e0‖≤ε ∧
      ∀u:ℝ,|u|<16*r→∃e:ℂ,‖e‖≤ε ∧ F (u:ℂ)=M (u:ℂ)*((1+e)/(1+e0)) from by
    have ht:=hreal δ ⟨hδ.1,hδ.2.trans_le hRr'⟩ g k J hs hh hk ε hε.le hP hrel
    dsimp only at ht
    refine ⟨_,ht.1,?_⟩
    intro u hu
    exact ht.2 u (hu.trans_le (h16.le.trans (mul_le_mul_of_nonneg_right hRr' hsqrt.le)))
  exact centered_slit_comparison F M r (D*Real.exp (E*(16*r)^2)) ε hr (by positivity)
    hε hεhalf hFa hMa hMb hpos e0 he0 hrealtrace w hw

lemma critical_optimal_comparison_gevrey_one
    (d:CriticalGaussianCoordinateData)(P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B κ a H0:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(ha:0<a)(hH0:0<H0)
    (hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)
    (hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ))
    (hmodels:∀g:ℕ,H0≤(complexity g p:ℝ)→
      let h:ℝ:=complexity g p
      let J:=⌊κ*h⌋₊
      B*((J:ℝ)+1)/h≤1/2 ∧
      (∀Y∈Icc (0:ℝ) y₀,1/2≤‖HigherOrder.finiteMarkedFactor L h J (Y:ℂ)‖) ∧
      (∀Y∈Ico (0:ℝ) y₀,|(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
        HigherOrder.realFiniteMarkedFactor P p h J Y-1|≤2*C*Real.exp (-a*h))):
    ∃(Q:ℂ→ℂ)(R τ b C0 H:ℝ),AnalyticAt ℂ Q 0 ∧ Q 0=1 ∧
      (∀ᶠδ:ℝ in 𝓝 0,0<δ→Q (δ:ℂ)=(WP.Theta (y₀-δ):ℂ)) ∧
      0<R ∧ R<y₀ ∧ 0<τ ∧ 0<b ∧ 0<C0 ∧ 0<H ∧ H0≤H ∧
      ∀g:ℕ,H≤(complexity g p:ℝ)→∀δ∈Ioo (0:ℝ) R,
      ∀k:ℕ,(k:ℝ)=(complexity g p:ℝ)*Psi (XR (y₀-δ))→
      ∀w:ℂ,‖w‖≤τ*Real.sqrt (complexity g p:ℝ)→
      let h:ℝ:=complexity g p
      let J:=⌊κ*h⌋₊
      let x:ℝ:=XR (y₀-δ)
      let σ:ℝ:=Real.sqrt (h*euler Psi x)
      ‖centeredMarkedGenerating P g p k x σ w-
        d.centeredFiniteMarkedModel Q p L h J (δ:ℂ) w‖≤C0*Real.exp (-b*h):=by
  obtain ⟨Q,R,D,E,hQa,hQ0,hQphys,hR,hRy,hD,hE,hcomp⟩:=
    critical_centered_complex_comparison_gevrey_one d P p hp Ω L C B hΩ hcover hC hB hLa hLr hLb
  obtain ⟨τ,b,C0,H1,hτ,hb,hC0,hH1,hwindow⟩:=
    slit_gevrey_one_window_constants R D E C a hR hD hE hC ha
  let H:ℝ:=max H0 (max H1 1)
  have hH:0<H:=hH0.trans_le (le_max_left _ _)
  refine ⟨Q,R,τ,b,C0,H,hQa,hQ0,hQphys,hR,hRy,hτ,hb,hC0,hH,le_max_left _ _,?_⟩
  intro g hg δ hδ k hk w hw
  dsimp only
  let h:ℝ:=complexity g p
  let J:=⌊κ*h⌋₊
  let r:ℝ:=τ*Real.sqrt h
  have hg0:H0≤h:=(le_max_left _ _).trans hg
  have hg1:H1≤h:=((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hh1:1≤h:=((le_max_right _ _).trans (le_max_right _ _)).trans hg
  have hs:Stable g p:=by
    have hn:1≤complexity g p:=by exact_mod_cast (show (1:ℝ)≤(complexity g p:ℝ) from hh1)
    unfold Stable complexity at *
    omega
  have hm:=hmodels g hg0
  have hn:=hwindow h hg1
  have hε:0<2*C*Real.exp (-a*h):=by positivity
  have hr:0<r:=mul_pos hτ (Real.sqrt_pos.mpr hn.1)
  have hw':‖w‖≤3*r/2:=by change ‖w‖≤_ at hw;linarith
  have ht:=hcomp δ hδ g k J hs hn.1 hk hm.1 hm.2.1
    (2*C*Real.exp (-a*h)) hε hn.2.1 hm.2.2 r hr hn.2.2.1 w hw'
  exact ht.trans hn.2.2.2

lemma critical_common_centered_model_fourier_gevrey_one_integrability
    (d:CriticalGaussianCoordinateData) (Q:ℂ→ℂ) (p:ℕ) (f:ℕ→ℂ→ℂ)
    (Ω:Set ℂ) (C B:ℝ) (hQ:AnalyticAt ℂ Q 0) (hQ0:Q 0=1)
    (hΩ:IsOpen Ω) (hcover:(y₀:ℂ)∈Ω) (hC:0<C) (hB:0<B)
    (hf:∀j,AnalyticOnNhd ℂ (f j) Ω)
    (hbound:∀j z,z∈Ω→‖f j z‖≤C*B^j*(j.factorial:ℝ)) :
    ∃R ρ:ℝ,0<R ∧ 0<ρ ∧ ∀δ:ℂ,‖δ‖<R→∀τ∈Ioc (0:ℝ) ρ,
      ∀h:ℝ,1≤h→∀J:ℕ,IntegrableOn
        (fun t:ℝ=>d.centeredFiniteMarkedModel Q p f h J δ (Complex.I*(t:ℂ)))
        (Icc (-(τ*Real.sqrt h)) (τ*Real.sqrt h)) := by
  obtain ⟨W,ρ,R,S,D,Cw,hρ,hR,hS,hD,hCw,hρR,hρS,hdata⟩:=
    critical_uniform_morse_model_domain_gevrey_one d Q p f Ω C B hQ hQ0 hΩ hcover hC hB hf hbound
  refine ⟨ρ,ρ,hρ,hρ,?_⟩
  intro δ hδ τ hτ h hh1 J
  have hh:0<h:=zero_lt_one.trans_le hh1
  have hs:0<Real.sqrt h:=Real.sqrt_pos.mpr hh
  have hτ0:0<τ:=hτ.1
  let T:ℝ:=τ*Real.sqrt h
  have hT:0<T:=mul_pos hτ0 hs
  have hscale : T/Real.sqrt h = τ := by
    dsimp [T]
    exact mul_div_cancel_right₀ τ hs.ne'
  obtain ⟨hφ,hU,hmap,hphase,ha,hb,htrans,hbnd,hend⟩:=hdata δ hδ
  have hm:MapsTo (fun t:ℝ=>((t/Real.sqrt h:ℝ):ℂ)) (Icc (-T) T) (Metric.ball 0 S) := by
    intro t ht
    rw[Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs]
    have hnorm:|t|≤T:=abs_le.mpr ⟨by linarith[ht.1],ht.2⟩
    calc _ ≤ T/Real.sqrt h:=div_le_div_of_nonneg_right hnorm hs.le
         _ = τ:=hscale
         _ < S:=hτ.2.trans_lt hρS
  have hpoint:Continuous (fun t:ℝ=>((t/Real.sqrt h:ℝ):ℂ)):=by fun_prop
  have hφc:ContinuousOn (fun t:ℝ=>d.kernel.centeredPhase d.L d.q (δ,((t/Real.sqrt h:ℝ):ℂ))) (Icc (-T) T):=
    hφ.continuousOn.comp hpoint.continuousOn hm
  have hac:ContinuousOn (fun t:ℝ=>finiteMorseAmplitude (fun s u=>d.preMorseAmplitude Q p f s (δ,u)) h J ((t/Real.sqrt h:ℝ):ℂ)) (Icc (-T) T) := by
    apply continuousOn_finsetSum (Finset.range (J+1))
    intro s hs
    exact ((ha s).continuousOn.comp hpoint.continuousOn hm).div_const _
  have hc:ContinuousOn (fun t:ℝ=>d.centeredFiniteMarkedModel Q p f h J δ (Complex.I*(t:ℂ))) (Icc (-T) T) := by
    have he:(fun t:ℝ=>d.centeredFiniteMarkedModel Q p f h J δ (Complex.I*(t:ℂ)))=
        (fun t:ℝ=>Complex.exp ((h:ℂ)*d.kernel.centeredPhase d.L d.q (δ,((t/Real.sqrt h:ℝ):ℂ)))*
          finiteMorseAmplitude (fun s u=>d.preMorseAmplitude Q p f s (δ,u)) h J ((t/Real.sqrt h:ℝ):ℂ)/
          HigherOrder.finiteMarkedFactor f h J ((y₀:ℂ)-δ)):=by funext t;exact d.centered_model_fourier_value Q p f h J δ t
    rw[he]
    exact ((Complex.continuous_exp.comp_continuousOn (hφc.const_mul _)).mul hac).div_const _
  exact hc.integrableOn_Icc
end WP.Analysis.V5
