import Papers.WP.Proof.HigherOrder.V5OriginMarkedAmplitude
import Papers.WP.Proof.Volumes.StrongOptimalModel

/-! The original origin phase and amplitude have G1 source bounds. For an
already fixed marked family and order, the same actual finite model has
proved analytic growth and the real normalized marked-model estimate. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.HigherOrder.V5
lemma strong_origin_source_gevrey_one (P:PsiTheory)(p:ℕ)
    (Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)
    (hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)
    (hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j (Y:ℂ)=(markedCoefficient P p j Y:ℂ))
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)):
    ∃(S Bc:ℂ→ℂ)(ρ D Cs:ℝ),0<ρ ∧ ρ<xCritical ∧ 0<D ∧ 0<Cs ∧
      AnalyticAt ℂ S 0 ∧ S 0=0 ∧ deriv S 0=2 ∧ Bc 0=1 ∧
      (∀x∈Icc (0:ℝ) ρ,S (x:ℂ)=(extractionS x:ℂ) ∧
        (x:ℂ)*deriv S (x:ℂ)=(WP.Psi x:ℂ) ∧ Bc (x:ℂ)=(extractionB p x:ℂ)) ∧
      (∀z:ℂ,‖z‖≤ρ→AnalyticAt ℂ S z ∧ ‖S z‖≤Cs*‖z‖ ∧
        AnalyticAt ℂ Bc z ∧ ‖Bc z-1‖≤1/2 ∧ PositiveConvolution.planarInverse P z∈Ω) ∧
      (∀j,AnalyticOnNhd ℂ (originMarkedAmplitude P p j Bc L) (Metric.ball 0 ρ)) ∧
      (∀j z,‖z‖≤ρ→‖originMarkedAmplitude P p j Bc L z‖≤D*B^j*(j.factorial:ℝ)) ∧
      (∀x∈Ioo (0:ℝ) ρ,∀θ:ℝ,
        (S ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))-S (x:ℂ)).re≤-(x/2)*(1-Real.cos θ)):=by
  obtain ⟨Bc,ρ0,D,hρ0,hρ0x,hD,hBc0,hBphys,hlocal,hAa,hAb,hAr⟩:=
    origin_marked_amplitude_family_gevrey_one P p Ω L C B hΩ hcover hC hB hLa hLr hLb
  obtain ⟨S,hSa,hS0,hSd,hSphys⟩:=Analysis.exists_extractionS_origin_complex_phase
  obtain ⟨rs,Cs,hrs,hCs,hSbound⟩:=Analysis.complex_analytic_zero_linear_bound S hSa hS0
  obtain ⟨rr,hrr,hrealball⟩:=Metric.eventually_nhds_iff.mp hSphys
  have hBcA:AnalyticAt ℂ Bc 0:=(hlocal 0 (by simpa using hρ0.le)).1
  have hBcnear:∀ᶠz:ℂ in 𝓝 0,‖Bc z-1‖<(1/2:ℝ):=by
    have hc:ContinuousAt (fun z:ℂ=>‖Bc z-1‖) 0:=(hBcA.continuousAt.sub continuous_const.continuousAt).norm
    have hz:‖Bc 0-1‖<(1/2:ℝ):=by rw[hBc0,sub_self,norm_zero];norm_num
    exact hc.tendsto.eventually (eventually_lt_nhds hz)
  obtain ⟨rb,hrb,hBcball⟩:=Metric.eventually_nhds_iff.mp hBcnear
  have hSreal:∀ᶠx:ℝ in 𝓝 0,0≤x→(S (x:ℂ)).im=0:=by
    filter_upwards[hSphys] with x hx hxp
    rw[(hx hxp).1,Complex.ofReal_im]
  obtain ⟨rc,hrc,hcircle⟩:=Analysis.origin_phase_circle_decay_of_real_germ S hSa hSd hSreal
  let ρ:ℝ:=min ρ0 (min rs (min (rr/2) (min (rb/2) (rc/2))))
  have hρ:0<ρ:=lt_min hρ0 (lt_min hrs (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hρ0':ρ≤ρ0:=min_le_left _ _
  have hρs:ρ≤rs:=(min_le_right _ _).trans (min_le_left _ _)
  have hρrr:ρ≤rr/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρrb:ρ≤rb/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρrc:ρ≤rc/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρx:ρ<xCritical:=hρ0'.trans_lt hρ0x
  refine ⟨S,Bc,ρ,D,Cs,hρ,hρx,hD,hCs,hSa,hS0,hSd,hBc0,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hxi:x∈Ico (0:ℝ) xCritical:=⟨hx.1,hx.2.trans_lt hρx⟩
    have hs:=hrealball (y:=x) (by rw[Real.dist_eq,sub_zero,abs_of_nonneg hx.1];linarith[hx.2]) hx.1
    exact ⟨hs.1,hs.2,(hBphys x hxi).2⟩
  · intro z hz
    have hs:=hSbound z (hz.trans hρs)
    have hb:=hlocal z (hz.trans hρ0')
    have hn:‖Bc z-1‖≤(1/2:ℝ):=(hBcball (y:=z) (by rw[dist_zero_right];linarith)).le
    exact ⟨hs.1,hs.2,hb.1,hn,hb.2.2⟩
  · intro j
    exact (hAa j).mono (Metric.ball_subset_ball hρ0')
  · intro j z hz
    exact hAb j z (hz.trans hρ0')
  · intro x hx θ
    exact hcircle x ⟨hx.1,by linarith[hx.2]⟩ θ

lemma fixed_origin_models_gevrey_one_of_strong_source
    (P:PsiTheory) (p:ℕ) (_hp:1≤p)
    (Ω:Set ℂ) (L:ℕ→ℂ→ℂ) (C B κ a H₀:ℝ)
    (_hΩ:IsOpen Ω) (hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C) (_hB:0<B) (_hκ:0<κ) (_ha:0<a) (hH₀:0<H₀)
    (hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)
    (_hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j Y=(markedCoefficient P p j Y:ℂ))
    (_hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ))
    (hmodel: ∀g:ℕ,H₀≤(complexity g p:ℝ)→
        let h:ℝ:=complexity g p
        let J:=⌊κ*h⌋₊
        (∀z∈Ω,‖finiteMarkedFactor L h J z-1‖≤2*C*B/h ∧
          1/2≤‖finiteMarkedFactor L h J z‖ ∧
          ‖finiteMarkedFactor L h J z‖≤2 ∧ finiteMarkedFactor L h J z≠0) ∧
        (∀Y∈Icc (0:ℝ) y₀,
          finiteMarkedFactor L h J (Y:ℂ)=(realFiniteMarkedFactor P p h J Y:ℂ)) ∧
        (∀Y∈Ico (0:ℝ) y₀,
          |(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
            realFiniteMarkedFactor P p h J Y-1|≤2*C*Real.exp (-a*h)))
    (S Bc:ℂ→ℂ)(ρ Cs:ℝ)(_hρ:0<ρ)(hρx:ρ<xCritical)(hCs:0<Cs)
    (hSbound:∀z:ℂ,‖z‖≤ρ→AnalyticAt ℂ S z ∧ ‖S z‖≤Cs*‖z‖)
    (hlocal:∀z:ℂ,‖z‖≤ρ→AnalyticAt ℂ Bc z ∧ ‖Bc z‖≤2 ∧ PositiveConvolution.planarInverse P z∈Ω)
    (hSphys:∀x∈Icc (0:ℝ) ρ,S (x:ℂ)=(extractionS x:ℂ))
    (hBphys:∀x∈Icc (0:ℝ) ρ,Bc (x:ℂ)=(extractionB p x:ℂ)):
    ∃H D E:ℝ,H₀≤H ∧ 0<H ∧ 0<D ∧ 0<E ∧
      ∀g:ℕ,H≤(complexity g p:ℝ)→
        let h:ℝ:=complexity g p
        let J:=⌊κ*h⌋₊
        (∀z:ℂ,‖z‖≤ρ→AnalyticAt ℂ (normalizedFiniteMarkedModel P g p S Bc L J) z ∧
          ‖normalizedFiniteMarkedModel P g p S Bc L J z‖≤D*Real.exp (D*h*‖z‖)) ∧
        (∀x∈Icc (0:ℝ) ρ,normalizedFiniteMarkedModel P g p S Bc L J (x:ℂ)≠0 ∧
          ‖normalizedMarkedGenerating P g p (x:ℂ)/normalizedFiniteMarkedModel P g p S Bc L J (x:ℂ)-1‖≤
            E*Real.exp (-a*h)):=by
  let D:ℝ:=Cs+4
  let H:ℝ:=max H₀ 1
  have hD:0<D:=by dsimp[D];linarith
  have hH:0<H:=hH₀.trans_le (le_max_left _ _)
  refine ⟨H,D,2*C,le_max_left _ _,hH,hD,by positivity,?_⟩
  intro g hg
  dsimp only
  let h:ℝ:=complexity g p
  let J:=⌊κ*h⌋₊
  have hh:0<h:=hH.trans_le hg
  have hg₀:H₀≤h:=(le_max_left _ _).trans hg
  have hh1:1≤h:=(le_max_right _ _).trans hg
  have hs:Stable g p:=by
    have hn:1≤complexity g p:=by exact_mod_cast (show (1:ℝ)≤(complexity g p:ℝ) from hh1)
    unfold Stable complexity at *;omega
  have hm:=hmodel g hg₀
  have hPana:=finiteMarkedFactor_analyticOnNhd Ω L h J hLa
  refine ⟨?_,?_⟩
  · intro z hz
    have hl:=hlocal z hz
    have hsbound:=hSbound z hz
    have hYca:=PositiveConvolution.planarInverse_analyticAt P z (hz.trans_lt hρx)
    have hPbound:‖finiteMarkedFactor L h J (PositiveConvolution.planarInverse P z)‖≤2:=
      (hm.1 _ hl.2.2).2.2.1
    have hAa:AnalyticAt ℂ (normalizedFiniteMarkedModel P g p S Bc L J) z:=
      ((analyticAt_const.mul hsbound.1).cexp.mul hl.1).mul ((hPana _ hl.2.2).comp hYca)
    refine ⟨hAa,?_⟩
    have hex:‖Complex.exp ((complexity g p:ℂ)*S z)‖≤Real.exp (D*h*‖z‖):=by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw[norm_mul,Complex.norm_natCast]
      have ht:=mul_le_mul_of_nonneg_left hsbound.2 (Nat.cast_nonneg (complexity g p): (0:ℝ)≤complexity g p)
      have hd:Cs≤D:=by dsimp[D];linarith
      have ht':Cs*‖z‖≤D*‖z‖:=mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      nlinarith[mul_le_mul_of_nonneg_left ht' hh.le]
    unfold normalizedFiniteMarkedModel
    rw[norm_mul,norm_mul]
    have hprod:=mul_le_mul (mul_le_mul hex hl.2.1 (norm_nonneg _) (Real.exp_pos _).le)
      hPbound (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (by norm_num:(0:ℝ)≤2))
    have hd4:(4:ℝ)≤D:=by dsimp[D];linarith
    have ht:=mul_le_mul_of_nonneg_right hd4 (Real.exp_pos (D*h*‖z‖)).le
    nlinarith
  · intro x hx
    have hxi:x∈Ico (0:ℝ) xCritical:=⟨hx.1,hx.2.trans_lt hρx⟩
    have hy:=(inverseY_branch x hxi).1
    have hyc:inverseY x∈Icc (0:ℝ) y₀:=⟨hy.1,hy.2.le⟩
    have hPL:=hm.2.1 _ hyc
    have hPne:realFiniteMarkedFactor P p h J (inverseY x)≠0:=by
      intro he
      have hnonzero:finiteMarkedFactor L h J (inverseY x:ℂ)≠0:=(hm.1 _ (hcover _ hyc)).2.2.2
      apply hnonzero
      rw[hPL,he,Complex.ofReal_zero]
    have hbval: Bc (x:ℂ)=(extractionB p x:ℂ):=hBphys x hx
    have hmreal:=normalizedFiniteMarkedModel_real P g p hs S Bc L J x hxi (hSphys x hx) hbval hPL
    have hM0:markedModel g p 0≠0:=(markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩).ne'
    have hMY:markedModel g p (inverseY x)≠0:=(markedModel_pos_parameter g p hs _ hy).ne'
    refine ⟨?_,?_⟩
    · rw[hmreal]
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero hMY hM0) hPne)
    · rw[normalized_model_real_relative_error_identity P g p hs S Bc L J x hxi (hSphys x hx) hbval hPL hPne]
      have ht:=hm.2.2 (inverseY x) hy
      simpa only[(inverseY_branch x hxi).2] using ht
end WP.HigherOrder.V5
