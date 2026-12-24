import Papers.WP.Proof.HigherOrder.V5FixedMorseExtraction
import Papers.WP.Proof.Volumes.CriticalModelGrowth

/-! The same actual critical finite centered model has genuine G1 common
analytic growth under the linear source budget. The existing lens and
physical normalization remain unchanged. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma critical_pre_morse_amplitude_family_gevrey_one
    (d:CriticalGaussianCoordinateData) (p:ℕ) (Ω:Set ℂ) (L:ℕ→ℂ→ℂ) (C B:ℝ)
    (hΩ:IsOpen Ω) (hcover:(y₀:ℂ)∈Ω) (hC:0<C) (hB:0<B)
    (hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)):
    ∃(Q:ℂ→ℂ)(ρ D:ℝ),AnalyticAt ℂ Q 0 ∧ Q 0=1 ∧
      (∀ᶠδ:ℝ in 𝓝 0,0<δ→Q (δ:ℂ)=(WP.Theta (y₀-δ):ℂ)) ∧
      0<ρ ∧ 0<D ∧
      (∀j,AnalyticOnNhd ℂ (d.preMorseAmplitude Q p L j) (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ)) ∧
      (∀(j:ℕ)(δ u:ℂ),‖δ‖<ρ→‖u‖<ρ→‖d.preMorseAmplitude Q p L j (δ,u)‖≤D*B^j*(j.factorial:ℝ)):=by
  obtain ⟨Q,hQ,hQ0,hQr⟩:=exists_criticalThetaUnit
  let A:ℂ × ℂ→ℂ:=d.kernel.jointAmplitude Q p d.q
  let y:ℂ × ℂ→ℂ:=fun z=>(y₀:ℂ)-z.1*d.q z
  have hA:AnalyticAt ℂ A (0,0):=d.kernel.jointAmplitude_analytic Q hQ hQ0 p d.q d.q_analytic d.q_zero
  have hy:AnalyticAt ℂ y (0,0):=analyticAt_const.sub (analyticAt_fst.mul d.q_analytic)
  have hy0:y (0,0)=(y₀:ℂ):=by dsimp[y];simp only[zero_mul,sub_zero]
  obtain ⟨ρ,D,hρ,hD,hfamA,hfamB⟩:=analytic_composition_product_gevrey_one A y y₀ hA hy hy0
    Ω hΩ hcover L C B hC hB hLa hLb
  refine ⟨Q,ρ,D,hQ,hQ0,hQr,hρ,hD,?_,?_⟩
  · intro j z hz
    have hn:‖z‖<ρ:=by simpa only[Set.mem_prod,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] using hz
    exact hfamA j z (by simpa only[Metric.mem_ball,dist_zero_right] using hn)
  · intro j δ u hδ hu
    exact hfamB j (δ,u) (by simpa only[Prod.norm_def,max_lt_iff] using And.intro hδ hu)


lemma critical_centered_finite_model_gevrey_one_bound_at
    (d:CriticalGaussianCoordinateData) (Q:ℂ→ℂ) (p:ℕ) (L:ℕ→ℂ→ℂ)
    (h B Da E:ℝ) (J:ℕ) (δ w:ℂ) (hh:0<h) (hB:0<B) (hDa:0≤Da)
    (hbudget:B*((J:ℝ)+1)/h≤1/2)
    (hden:1/2≤‖HigherOrder.finiteMarkedFactor L h J ((y₀:ℂ)-δ)‖)
    (hphase:‖Complex.exp ((h:ℂ)*d.kernel.centeredPhase d.L d.q
        (δ,-Complex.I*w/(Real.sqrt h:ℂ)))‖≤Real.exp (E*‖w‖^2))
    (hamp:∀j:ℕ,‖d.preMorseAmplitude Q p L j (δ,-Complex.I*w/(Real.sqrt h:ℂ))‖≤
      Da*B^j*(j.factorial:ℝ)):
    ‖d.centeredFiniteMarkedModel Q p L h J δ w‖≤4*Da*Real.exp (E*‖w‖^2):=by
  have hs := finiteMorseAmplitude_gevrey_one_norm_bound
    (fun j _ => d.preMorseAmplitude Q p L j (δ,-Complex.I*w/(Real.sqrt h:ℂ)))
    Da B h J 0 hDa hB.le hh (fun j _ => hamp j) hbudget
  change ‖∑j∈Finset.range (J+1),d.preMorseAmplitude Q p L j
    (δ,-Complex.I*w/(Real.sqrt h:ℂ))/(h:ℂ)^j‖ ≤ 2*Da at hs
  have hdp:0<‖HigherOrder.finiteMarkedFactor L h J ((y₀:ℂ)-δ)‖:=by linarith
  unfold CriticalGaussianCoordinateData.centeredFiniteMarkedModel
  dsimp only
  rw[norm_div,norm_mul]
  apply (div_le_iff₀ hdp).mpr
  have hm:=mul_le_mul hphase hs (norm_nonneg _) (Real.exp_pos _).le
  have hl:=mul_le_mul_of_nonneg_left hden (show 0≤4*Da*Real.exp (E*‖w‖^2) by positivity)
  nlinarith


lemma critical_centered_finite_model_uniform_gevrey_one_bound
    (d:CriticalGaussianCoordinateData) (p:ℕ) (Ω:Set ℂ) (L:ℕ→ℂ→ℂ) (C B:ℝ)
    (hΩ:IsOpen Ω) (hcover:(y₀:ℂ)∈Ω) (hC:0<C) (hB:0<B)
    (hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)):
    ∃(Q:ℂ→ℂ)(ρ D E:ℝ),AnalyticAt ℂ Q 0 ∧ Q 0=1 ∧
      (∀ᶠδ:ℝ in 𝓝 0,0<δ→Q (δ:ℂ)=(WP.Theta (y₀-δ):ℂ)) ∧
      0<ρ ∧ 0<D ∧ 0<E ∧ ∀δ:ℂ,‖δ‖<ρ→∀h:ℝ,0<h→∀J:ℕ,
      B*((J:ℝ)+1)/h≤1/2→
      1/2≤‖HigherOrder.finiteMarkedFactor L h J ((y₀:ℂ)-δ)‖→
      AnalyticOnNhd ℂ (d.centeredFiniteMarkedModel Q p L h J δ) (Metric.ball 0 (ρ*Real.sqrt h)) ∧
        ∀w:ℂ,‖w‖<ρ*Real.sqrt h→‖d.centeredFiniteMarkedModel Q p L h J δ w‖≤D*Real.exp (E*‖w‖^2):=by
  obtain ⟨Q,Ra,Da,hQa,hQ0,hQr,hRa,hDa,hAa,hAb⟩:=
    critical_pre_morse_amplitude_family_gevrey_one d p Ω L C B hΩ hcover hC hB hLa hLb
  obtain ⟨Rp,E,hRp,hE,hphase⟩:=d.centered_exponential_bound
  let F:ℂ × ℂ→ℂ:=d.kernel.centeredPhase d.L d.q
  have hFa:AnalyticAt ℂ F (0,0):=d.kernel.centeredPhase_analytic d.L d.q d.L_analytic d.q_analytic d.q_zero
  obtain ⟨Rf,hRf,hFball⟩:=hFa.exists_ball_analyticOnNhd
  let ρ:ℝ:=min Rp (min Ra Rf)
  have hρ:0<ρ:=lt_min hRp (lt_min hRa hRf)
  have hρp:ρ≤Rp:=min_le_left _ _
  have hρa:ρ≤Ra:=(min_le_right _ _).trans (min_le_left _ _)
  have hρf:ρ≤Rf:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Q,ρ,4*Da,E,hQa,hQ0,hQr,hρ,by positivity,hE,?_⟩
  intro δ hδ h hh J hbudget hden
  have hs:0<Real.sqrt h:=Real.sqrt_pos.mpr hh
  let T:ℂ→ℂ × ℂ:=fun w=>(δ,-Complex.I*w/(Real.sqrt h:ℂ))
  have hTa:∀w:ℂ,AnalyticAt ℂ T w:=by intro w;dsimp[T];fun_prop
  have hTu(w:ℂ)(hw:‖w‖<ρ*Real.sqrt h):‖-Complex.I*w/(Real.sqrt h:ℂ)‖<ρ:=by
    rw[norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_of_nonneg hs.le]
    exact (div_lt_iff₀ hs).mpr hw
  have hTprod(w:ℂ)(hw:‖w‖<ρ*Real.sqrt h):T w∈Metric.ball 0 Ra ×ˢ Metric.ball 0 Ra:=by
    have hu:=hTu w hw
    exact ⟨by simpa only[Metric.mem_ball,dist_zero_right,T] using hδ.trans_le hρa,
      by simpa only[Metric.mem_ball,dist_zero_right,T] using hu.trans_le hρa⟩
  have hFT(w:ℂ)(hw:‖w‖<ρ*Real.sqrt h):AnalyticAt ℂ (fun v:ℂ=>F (T v)) w:=by
    have hp:‖T w‖<Rf:=by
      change max ‖δ‖ ‖-Complex.I*w/(Real.sqrt h:ℂ)‖<Rf
      exact max_lt (hδ.trans_le hρf) ((hTu w hw).trans_le hρf)
    have ht:AnalyticAt ℂ F (T w):=hFball _ (by
      change dist (T w) 0<Rf
      simpa only[dist_zero_right] using hp)
    exact ht.comp (hTa w)
  refine ⟨?_,?_⟩
  · intro w hw
    have hw':‖w‖<ρ*Real.sqrt h:=by simpa only[Metric.mem_ball,dist_zero_right] using hw
    have hExp:AnalyticAt ℂ (fun v:ℂ=>Complex.exp ((h:ℂ)*F (T v))) w:=
      (analyticAt_const.mul (hFT w hw')).cexp
    have hSum:AnalyticAt ℂ (fun v:ℂ=>∑j∈Finset.range (J+1),d.preMorseAmplitude Q p L j (T v)/(h:ℂ)^j) w:=by
      apply Finset.analyticAt_fun_sum
      intro j hj
      exact ((hAa j _ (hTprod w hw')).comp (hTa w)).div_const
    exact (hExp.mul hSum).div_const
  · intro w hw
    apply critical_centered_finite_model_gevrey_one_bound_at d Q p L h B Da E J δ w hh hB hDa.le hbudget hden
    · exact hphase δ (hδ.trans_le hρp) h hh w
        (hw.trans_le (mul_le_mul_of_nonneg_right hρp hs.le))
    · intro j
      exact hAb j δ _ (hδ.trans_le hρa) ((hTu w hw).trans_le hρa)
end WP.Analysis.V5
