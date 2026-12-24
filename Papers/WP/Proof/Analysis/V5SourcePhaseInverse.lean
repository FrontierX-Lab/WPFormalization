import Papers.WP.Proof.Analysis.AnalyticImplicitScalar
import Papers.WP.Proof.Analysis.ParameterCancellation
noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology
lemma exists_source_phase_inverse (C:ℂ × ℂ → ℂ) (x:ℂ → ℂ)
    (hC:AnalyticAt ℂ C 0) (hCne:C 0≠0) (hx:AnalyticAt ℂ x 0) (hx0:x 0=0)
    (hsaddle:∀ᶠν:ℂ in 𝓝 0,x ν*C (x ν,ν)=ν):
    ∃Y:ℂ × ℂ → ℂ,AnalyticAt ℂ Y 0∧Y 0=0∧
      (∀ᶠv:ℂ × ℂ in 𝓝 0,Y v*C (Y v,v.1)=v.2)∧
      (∀ᶠν:ℂ in 𝓝 0,Y (ν,0)=0∧Y (ν,ν)=x ν)∧
      (∀ᶠv:ℂ × ℂ in 𝓝 0,Y (v.2,v.1*C v)=v.1):=by
  let F:((ℂ × ℂ) × ℂ) → ℂ:=fun p=>p.2*C (p.2,p.1.1)-p.1.2
  have hp1:AnalyticAt ℂ (fun p:(ℂ × ℂ) × ℂ=>p.1.1) 0:=
    (analyticAt_fst (𝕜:=ℂ) (p:=(0:ℂ × ℂ))).comp (f:=fun p:(ℂ × ℂ) × ℂ=>p.1) analyticAt_fst
  have hp2:AnalyticAt ℂ (fun p:(ℂ × ℂ) × ℂ=>p.1.2) 0:=
    (analyticAt_snd (𝕜:=ℂ) (p:=(0:ℂ × ℂ))).comp (f:=fun p:(ℂ × ℂ) × ℂ=>p.1) analyticAt_fst
  have hcp:AnalyticAt ℂ (fun p:(ℂ × ℂ) × ℂ=>C (p.2,p.1.1)) 0:=
    hC.comp (f:=fun p:(ℂ × ℂ) × ℂ=>(p.2,p.1.1)) (analyticAt_snd.prod hp1)
  have hF:AnalyticAt ℂ F 0:=(analyticAt_snd.mul hcp).sub hp2
  have hc0:HasDerivAt (fun z:ℂ=>C (z,0)) (deriv (fun z:ℂ=>C (z,0)) 0) 0:=
    (hC.comp (f:=fun z:ℂ=>(z,0)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hd:HasDerivAt (fun z:ℂ=>F ((0:ℂ × ℂ),z)) (C 0) 0:=by
    convert! (hasDerivAt_id (0:ℂ)).mul hc0 using 1 <;>
      simp [F,Pi.mul_def,Prod.mk_zero_zero]
  have hc:HasDerivAt (fun y:ℂ=>((0:ℂ × ℂ),y)) ((0,1):(ℂ × ℂ) × ℂ) 0:=
    (hasDerivAt_const 0 (0:ℂ × ℂ)).prodMk (hasDerivAt_id 0)
  have hh:HasDerivAt (fun y:ℂ=>F ((0:ℂ × ℂ),y))
      (fderiv ℂ F 0 ((0,1):(ℂ × ℂ) × ℂ)) 0:=by
    simpa only[Function.comp_def] using hF.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hc
  have he:fderiv ℂ F 0 ((0,1):(ℂ × ℂ) × ℂ)=C 0:=hh.unique hd
  have hInv:(fderiv ℂ F 0 ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible:=by
    apply complex_clm_isInvertible_of_apply_one_ne_zero
    change fderiv ℂ F 0 ((0,1):(ℂ × ℂ) × ℂ)≠0
    rw[he]
    exact hCne
  obtain ⟨Y,hY,hY0,hYE,huniq,hder⟩:=exists_analytic_implicit_scalar F 0 hF hInv
  have hYE':∀ᶠv:ℂ × ℂ in 𝓝 0,Y v*C (Y v,v.1)=v.2:=by
    filter_upwards[hYE] with v hv
    have hv' : Y v*C (Y v,v.1)-v.2=0 := by simpa [F] using hv
    exact sub_eq_zero.mp hv'
  have haxisT:Tendsto (fun ν:ℂ=>((ν,0),(0:ℂ))) (𝓝 0) (𝓝 (0:(ℂ × ℂ) × ℂ)):=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt.tendsto
  have hdiagT:Tendsto (fun ν:ℂ=>((ν,ν),x ν)) (𝓝 0) (𝓝 (0:(ℂ × ℂ) × ℂ)):=by
    convert! ((continuous_id.prodMk continuous_id).continuousAt.prodMk hx.continuousAt).tendsto using 1
    simp [hx0]
    rfl
  have haxes':∀ᶠν:ℂ in 𝓝 0,Y (ν,0)=0∧Y (ν,ν)=x ν:=by
    filter_upwards[haxisT.eventually huniq,hdiagT.eventually huniq,hsaddle] with ν ha hd hs
    refine ⟨ha.mp ?_,hd.mp ?_⟩
    · simp[F]
    · simpa [F] using sub_eq_zero.mpr hs
  have hCt:ContinuousAt (fun v:ℂ × ℂ=>v.1*C v) 0:=continuous_fst.continuousAt.mul hC.continuousAt
  have hpT:Tendsto (fun v:ℂ × ℂ=>((v.2,v.1*C v),v.1)) (𝓝 0) (𝓝 (0:(ℂ × ℂ) × ℂ)):=by
    simpa only[Prod.fst_zero,Prod.snd_zero,zero_mul,Prod.mk_zero_zero] using
      ((continuous_snd.continuousAt.prodMk hCt).prodMk continuous_fst.continuousAt).tendsto
  refine ⟨Y,hY,hY0,hYE',haxes',?_⟩
  filter_upwards[hpT.eventually huniq] with v hv
  apply hv.mp
  dsimp [F]
  ring

end WP.Analysis.V5
