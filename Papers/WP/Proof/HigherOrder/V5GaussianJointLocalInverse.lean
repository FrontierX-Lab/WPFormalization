import Papers.WP.Proof.HigherOrder.V5GaussianNormalizer
import Papers.WP.Proof.Analysis.AnalyticImplicitScalar

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Ordinary analytic IFT applied to the actual W(Y,u)-w residual gives both
inverse equations, the normalized axis and its derivative. -/
lemma gaussian_joint_local_inverse (W : ℂ × ℂ → ℂ) (Y₀ : ℂ)
    (hW : AnalyticAt ℂ W (Y₀,0)) (haxis : ∀ᶠ Y : ℂ in 𝓝 Y₀, W (Y,0)=0)
    (hWd : deriv (fun u : ℂ => W (Y₀,u)) 0=1) :
    ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (Y₀,0) ∧ U (Y₀,0)=0 ∧
      (∀ᶠ Y : ℂ in 𝓝 Y₀, U (Y,0)=0) ∧ deriv (fun w : ℂ => U (Y₀,w)) 0=1 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (Y₀,0), W (v.1,U v)=v.2) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (Y₀,0), U (v.1,W v)=v.2 := by
  have hW0 : W (Y₀,0)=0 := haxis.self_of_nhds
  let T : (ℂ × ℂ) × ℂ → ℂ := fun v => W (v.1.1,v.2)-v.1.2
  have hf1 := (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ).analyticAt (((Y₀,0),0):(ℂ × ℂ) × ℂ)
  have hff : AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => v.1.1) ((Y₀,0),0) :=
    (analyticAt_fst : AnalyticAt ℂ (Prod.fst : ℂ × ℂ → ℂ) (Y₀,0)).comp
      (f := Prod.fst) (x := (((Y₀,0),0):(ℂ × ℂ) × ℂ)) hf1
  have hfs : AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => v.1.2) ((Y₀,0),0) :=
    (analyticAt_snd : AnalyticAt ℂ (Prod.snd : ℂ × ℂ → ℂ) (Y₀,0)).comp
      (f := Prod.fst) (x := (((Y₀,0),0):(ℂ × ℂ) × ℂ)) hf1
  have hTa : AnalyticAt ℂ T ((Y₀,0),0) :=
    (hW.comp (f := fun v : (ℂ × ℂ) × ℂ => (v.1.1,v.2))
      (x := (((Y₀,0),0):(ℂ × ℂ) × ℂ)) (hff.prod analyticAt_snd)).sub hfs
  have hT0 : T ((Y₀,0),0)=0 := by simp only [T,hW0,sub_zero]
  have hTd : HasDerivAt (fun u : ℂ => T ((Y₀,0),u)) 1 0 := by
    simpa only [T,sub_zero,hWd] using hW.curry_right.differentiableAt.hasDerivAt
  have hcurve : HasDerivAt (fun u : ℂ => (((Y₀,0):ℂ × ℂ),u))
      (((0,0),1):(ℂ × ℂ) × ℂ) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hDf := hTa.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hDval := hTd.unique hDf
  have hInv : (fderiv ℂ T ((Y₀,0),0) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    apply complex_clm_isInvertible_of_apply_one_ne_zero
    change fderiv ℂ T ((Y₀,0),0) ((0,0),1) ≠ 0
    rw [←hDval]
    norm_num
  obtain ⟨U,hU,hU0,hUeq,hUunique,_hUD⟩ := exists_analytic_implicit_scalar T ((Y₀,0),0) hTa hInv
  have hright : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y₀,0), W (v.1,U v)=v.2 := by
    filter_upwards [hUeq] with v hv
    simpa only [T,hT0,sub_eq_zero] using hv
  have hUaxis : ∀ᶠ Y : ℂ in 𝓝 Y₀, U (Y,0)=0 := by
    have ht : Tendsto (fun Y : ℂ => (((Y,0):ℂ × ℂ),(0:ℂ))) (𝓝 Y₀) (𝓝 (((Y₀,0),0):(ℂ × ℂ) × ℂ)) :=
      (show ContinuousAt (fun Y : ℂ => (((Y,0):ℂ × ℂ),(0:ℂ))) Y₀ by fun_prop).tendsto
    filter_upwards [ht.eventually hUunique,haxis] with Y hu hw
    apply hu.mp
    simp only [T,hw,sub_zero,hT0]
  have hleft : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y₀,0), U (v.1,W v)=v.2 := by
    have ht : Tendsto (fun v : ℂ × ℂ => ((v.1,W v),v.2)) (𝓝 (Y₀,0))
        (𝓝 (((Y₀,0),0):(ℂ × ℂ) × ℂ)) := by
      have hc : ContinuousAt (fun v : ℂ × ℂ => ((v.1,W v),v.2)) (Y₀,0) :=
        (continuous_fst.continuousAt.prodMk hW.continuousAt).prodMk continuous_snd.continuousAt
      simpa only [hW0] using hc.tendsto
    filter_upwards [ht.eventually hUunique] with v hv
    apply hv.mp
    simp only [T,sub_self,hT0]
  have hDU : deriv (fun w : ℂ => U (Y₀,w)) 0=1 := by
    have hs := hU.curry_right.differentiableAt.hasDerivAt
    have hWd' : HasDerivAt (fun u : ℂ => W (Y₀,u)) 1 (U (Y₀,0)) := by
      simpa only [hU0,hWd] using hW.curry_right.differentiableAt.hasDerivAt
    have hw : HasDerivAt (fun w : ℂ => W (Y₀,U (Y₀,w))) (deriv (fun w : ℂ => U (Y₀,w)) 0) 0 := by
      simpa only [one_mul,Function.comp_def] using hWd'.comp (h := fun w : ℂ => U (Y₀,w)) 0 hs
    have ht : Tendsto (fun w : ℂ => (Y₀,w)) (𝓝 0) (𝓝 (Y₀,(0:ℂ))) :=
      (show ContinuousAt (fun w : ℂ => (Y₀,w)) 0 by fun_prop).tendsto
    have he : (fun w : ℂ => W (Y₀,U (Y₀,w))) =ᶠ[𝓝 0] (fun w : ℂ => w) := ht.eventually hright
    exact (hw.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id 0)
  exact ⟨U,hU,hU0,hUaxis,hDU,hright,hleft⟩

end WP.HigherOrder.V5
