import Papers.WP.Proof.HigherOrder.V5StrongOriginSource
import Papers.WP.Proof.HigherOrder.V5OriginComparisonNumeric
import Papers.WP.Proof.HigherOrder.V5OriginNormalizerLower

/-! A fixed Cauchy circle proves actual origin coefficient comparison for the
whole sufficiently small density interval, including zero. Its factorial
normalization absorbs the circle loss and the explicit Q exponential penalty.
The same real marked G1 model is the only lower-level asymptotic input. -/
noncomputable section
open Set Filter WP.HigherOrder
open scoped Topology
namespace WP.Analysis.V5
-- The retained source tuple and coefficient normalization use the existing
-- origin comparison's one-million heartbeat allowance.
set_option maxHeartbeats 1000000 in
lemma origin_actual_coefficient_model_comparison_gevrey_one
    (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(f:ℕ→ℂ→ℂ)(C B κ a H0:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hκ:0<κ)(ha:0<a)(hH0:0<H0)
    (hf:∀j,AnalyticOnNhd ℂ (f j) Ω)
    (hrest:∀j Y,Y∈Icc (0:ℝ) y₀→f j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hbound:∀j z,z∈Ω→‖f j z‖≤C*B^j*(j.factorial:ℝ))
    (hmodels:∀g:ℕ,H0≤(complexity g p:ℝ)→
      let h:ℝ:=complexity g p
      let J:=⌊κ*h⌋₊
      B*((J:ℝ)+1)/h≤1/2 ∧
      (∀z∈Ω,‖HigherOrder.finiteMarkedFactor f h J z-1‖≤2*C*B/h ∧
        1/2≤‖HigherOrder.finiteMarkedFactor f h J z‖ ∧
        ‖HigherOrder.finiteMarkedFactor f h J z‖≤2 ∧ HigherOrder.finiteMarkedFactor f h J z≠0) ∧
      (∀Y∈Icc (0:ℝ) y₀,HigherOrder.finiteMarkedFactor f h J (Y:ℂ)=(HigherOrder.realFiniteMarkedFactor P p h J Y:ℂ)) ∧
      (∀Y∈Ico (0:ℝ) y₀,|(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
        HigherOrder.realFiniteMarkedFactor P p h J Y-1|≤2*C*Real.exp (-a*h))) :
    ∃ (S Bc : ℂ → ℂ) (ν0 Ce be H : ℝ), 0 < ν0 ∧ 0 < Ce ∧ 0 < be ∧ 0 < H ∧
      AnalyticAt ℂ S 0 ∧ AnalyticAt ℂ Bc 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S (t:ℂ) = (extractionS t:ℂ)) ∧
      (∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → Bc (t:ℂ) = (extractionB p t:ℂ)) ∧
      ∀ g k : ℕ, H ≤ (complexity g p:ℝ) → (k:ℝ)/(complexity g p:ℝ) ≤ ν0 →
      let h : ℝ := complexity g p
      let J := ⌊κ*h⌋₊
      ‖WP.coeff (iteratedDeriv p (Phi P g)) k/(extractionQ g p k:ℂ) -
        WP.coeff (HigherOrder.normalizedFiniteMarkedModel P g p S Bc f J) k /
          ((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ)‖ ≤ Ce*Real.exp (-be*h) := by
  obtain ⟨S,Bc,ρ,D,Cs,hρ,hρx,hD,hCs,hS,hS0,hSd,hBc0,htrace,hlocal,hAa,hAb,hcircle⟩ :=
    HigherOrder.V5.strong_origin_source_gevrey_one P p Ω f C B
      hΩ hcover hC hB hf hrest hbound
  have hSloc : ∀ z : ℂ, ‖z‖ ≤ ρ → AnalyticAt ℂ S z ∧ ‖S z‖ ≤ Cs*‖z‖ :=
    fun z hz => ⟨(hlocal z hz).1,(hlocal z hz).2.1⟩
  have hBloc : ∀ z : ℂ, ‖z‖ ≤ ρ → AnalyticAt ℂ Bc z ∧ ‖Bc z‖ ≤ 2 ∧
      PositiveConvolution.planarInverse P z ∈ Ω := by
    intro z hz
    have ht := hlocal z hz
    exact ⟨ht.2.2.1,(near_one_norm_bounds _ ht.2.2.2.1).2.1,ht.2.2.2.2⟩
  obtain ⟨H1,DM,E,hH01,hH1,hDM,hE,hdata⟩ :=
    HigherOrder.V5.fixed_origin_models_gevrey_one_of_strong_source P p hp Ω f C B κ a H0
      hΩ hcover hC hB hκ ha hH0 hf hrest hbound (fun g hg => (hmodels g hg).2) S Bc ρ Cs hρ hρx hCs
      hSloc hBloc (fun x hx => (htrace x hx).1) (fun x hx => (htrace x hx).2.2)
  let d : ℝ := min (ρ/18) (a/(36*DM))
  let r : ℝ := d/4
  let Cerr : ℝ := (E+2)*DM
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hr : 0 < r := by dsimp [r]; positivity
  have hdr : d ≤ ρ/18 := min_le_left _ _
  have hda : 36*DM*d ≤ a := by
    have ht := (le_div_iff₀ (by positivity : 0 < 36*DM)).mp
      (min_le_right (ρ/18) (a/(36*DM)))
    dsimp only [d]
    nlinarith
  have hCerr : 0 < Cerr := by dsimp [Cerr]; positivity
  have hrρ : r < ρ := by dsimp [r]; nlinarith
  have hSr : ∀ x ∈ Icc (0:ℝ) ρ, S (x:ℂ) = (extractionS x:ℂ) :=
    fun x hx => (htrace x hx).1
  have hBr : ∀ x ∈ Icc (0:ℝ) ρ, Bc (x:ℂ) = (extractionB p x:ℂ) :=
    fun x hx => (htrace x hx).2.2
  have hBn : ∀ x ∈ Icc (0:ℝ) ρ, ‖Bc (x:ℂ)-1‖ ≤ 1/2 := by
    intro x hx
    exact (hlocal (x:ℂ) (by rw [Complex.norm_of_nonneg hx.1]; exact hx.2)).2.2.2.1
  obtain ⟨κcap,Cq,hκcap,hCq,hQlower⟩ := extractionQ_normalized_linear_lower_of_source
    p S Bc ρ hρ hρx hS hS0 hSd hSr hBr hBn
  let ν0 : ℝ := min κcap (min (2*r) (Real.sqrt (a/(8*Cq))))
  have hν0 : 0 < ν0 := lt_min hκcap (lt_min (by positivity)
    (Real.sqrt_pos.mpr (by positivity)))
  have hνcap : ν0 ≤ κcap := min_le_left _ _
  have hνr : ν0 ≤ 2*r := (min_le_right _ _).trans (min_le_left _ _)
  have hνsq : Cq*ν0^2 ≤ a/8 := by
    have hνroot : ν0 ≤ Real.sqrt (a/(8*Cq)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hs := (pow_le_pow_left₀ hν0.le hνroot 2).trans_eq
      (Real.sq_sqrt (by positivity : 0 ≤ a/(8*Cq)))
    have ht := (le_div_iff₀ (by positivity : 0 < 8*Cq)).mp hs
    nlinarith
  let H : ℝ := max H1 1
  have hH : 0 < H := hH1.trans_le (le_max_left _ _)
  have hBc : AnalyticAt ℂ Bc 0 :=
    (hlocal 0 (by simpa only [norm_zero] using hρ.le)).2.2.1
  refine ⟨S,Bc,ν0,4*Cerr,a/8,H,hν0,by positivity,by positivity,hH,hS,hBc,?_,?_,?_⟩
  · filter_upwards [eventually_lt_nhds hρ] with t ht ht0
    exact hSr t ⟨ht0,ht.le⟩
  · filter_upwards [eventually_lt_nhds hρ] with t ht ht0
    exact hBr t ⟨ht0,ht.le⟩
  intro g k hg hk
  dsimp only
  let h : ℝ := complexity g p
  let J : ℕ := ⌊κ*h⌋₊
  let Qn : ℝ := Real.pi*extractionQ g p k/markedModel g p 0
  have hg1 : H1 ≤ h := (le_max_left _ _).trans hg
  have hh1 : 1 ≤ h := (le_max_right _ _).trans hg
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hst : Stable g p := by
    have hn : 0 < complexity g p := by
      exact_mod_cast (show (0:ℝ) < (complexity g p:ℝ) from hh)
    unfold Stable complexity at *
    omega
  have hklin : (k:ℝ) ≤ ν0*h := (div_le_iff₀ hh).mp hk
  have hm := hdata g hg1
  have hMball : AnalyticOnNhd ℂ (HigherOrder.normalizedFiniteMarkedModel P g p S Bc f J)
      (Metric.ball 0 ρ) := by
    intro z hz
    exact (hm.1 z (by exact (show ‖z‖ < ρ by
      simpa only [Metric.mem_ball,dist_zero_right] using hz).le)).1
  have hsmall (z : ℂ) (hz : ‖z‖ ≤ r) :
      ‖HigherOrder.normalizedMarkedGenerating P g p z -
        HigherOrder.normalizedFiniteMarkedModel P g p S Bc f J z‖ ≤ Cerr*Real.exp (-(a/4)*h) := by
    exact fixed_small_disk_comparison_gevrey_one _ _ ρ DM E a d h hρ hDM hE ha hd hdr hda hh1
      (HigherOrder.normalizedMarkedGenerating_analytic_disk P g p ρ hρx.le) hMball
      (fun w hw => (hm.1 w hw).2)
      (fun w hw => HigherOrder.normalizedMarkedGenerating_disk_domination P g p hp hst ‖w‖
        ⟨norm_nonneg _,hw.trans_lt hρx⟩ w le_rfl) hm.2 z hz
  have hQ := hQlower ν0 hν0 hνcap g hh1 k hklin
  have hQpos : 0 < Qn := lt_of_lt_of_le (by positivity) hQ
  have hFclosed : AnalyticOnNhd ℂ (HigherOrder.normalizedMarkedGenerating P g p)
      (Metric.closedBall 0 r) := by
    intro z hz
    exact HigherOrder.normalizedMarkedGenerating_analytic_disk P g p ρ hρx.le z
      (by simpa only [Metric.mem_ball,dist_zero_right] using
        (show ‖z‖ ≤ r by simpa only [Metric.mem_closedBall,dist_zero_right] using hz).trans_lt hrρ)
  have hMclosed : AnalyticOnNhd ℂ (HigherOrder.normalizedFiniteMarkedModel P g p S Bc f J)
      (Metric.closedBall 0 r) := by
    intro z hz
    exact (hm.1 z ((show ‖z‖ ≤ r by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz).trans hrρ.le)).1
  have he := fixed_circle_coefficient_error_bound _ _ h r Cerr (a/4) (Cq*ν0^2) ν0 Qn k
    hh hr hCerr.le hν0.le hνr hklin (by simpa only [neg_mul] using hQ) hFclosed hMclosed hsmall
  have hrate : Real.exp (-((a/4)-(Cq*ν0^2))*h) ≤ Real.exp (-(a/8)*h) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hνsq hh.le])
  have herror := he.trans (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ 4*Cerr))
  have hM0:markedModel g p 0≠0:=(markedModel_pos_parameter g p hst 0 ⟨le_rfl,y₀_pos⟩).ne'
  let c:ℂ:=((Real.pi/markedModel g p 0:ℝ):ℂ)
  have hc:c≠0:=by
    dsimp only[c]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hM0)
  have hn:WP.coeff (normalizedMarkedGenerating P g p) k=c*WP.coeff (iteratedDeriv p (Phi P g)) k:=by
    have hf:normalizedMarkedGenerating P g p=(fun z:ℂ=>c*iteratedDeriv p (Phi P g) z):=by
      funext z
      unfold normalizedMarkedGenerating
      dsimp[c]
      push_cast
      ring
    rw[hf,Analysis.coeff_const_mul]
  have hscale:(Qn:ℂ)=c*(extractionQ g p k:ℂ):=by
    dsimp[Qn,c]
    push_cast
    ring
  have hratio:WP.coeff (normalizedMarkedGenerating P g p) k/(Qn:ℂ)=
      WP.coeff (iteratedDeriv p (Phi P g)) k/(extractionQ g p k:ℂ):=by
    rw[hn,hscale]
    exact mul_div_mul_left _ _ hc
  rw[←hratio,←sub_div,norm_div,Complex.norm_of_nonneg hQpos.le]
  exact herror
end WP.Analysis.V5
