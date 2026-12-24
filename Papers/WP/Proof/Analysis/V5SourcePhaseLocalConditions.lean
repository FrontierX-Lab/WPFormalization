import Papers.WP.Proof.Analysis.V5SourcePhaseGerm

noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology

def sourcePhaseConstant (S x Q : ℂ → ℂ) (ν : ℂ) : ℂ :=
  S (x ν)-ν+ν*Complex.log (Q ν)

def sourcePhaseResidual (S x Q : ℂ → ℂ) (z ν : ℂ) : ℂ :=
  S z-Q ν*z+ν*Complex.log (Q ν)-sourcePhaseConstant S x Q ν

lemma source_saddle_residual_conditions (S x Q : ℂ → ℂ) (η : ℂ × ℂ → ℂ)
    (hS : AnalyticAt ℂ S 0) (hx : AnalyticAt ℂ x 0) (hQ : AnalyticAt ℂ Q 0)
    (hx0 : x 0 = 0) (hQne : Q 0 ≠ 0)
    (hsad : ∀ᶠ ν : ℂ in 𝓝 0, x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν)) :
    ∀ᶠ ν : ℂ in 𝓝 0,
      Q ν ≠ 0 ∧ sourcePhaseResidual S x Q (x ν) ν = 0 ∧
      deriv (fun z : ℂ => sourcePhaseResidual S x Q z ν) (x ν) = 0 ∧
      sourceForwardPhase x Q η (x ν,ν) = ν := by
  have hxt : Tendsto x (𝓝 0) (𝓝 0) := by simpa only [hx0] using hx.continuousAt.tendsto
  filter_upwards [hsad,hxt.eventually hS.eventually_analyticAt,hQ.continuousAt.eventually_ne hQne] with ν hs ha hn
  refine ⟨hn,?_,?_,?_⟩
  · dsimp [sourcePhaseResidual,sourcePhaseConstant]
    rw [hs.2]
    linear_combination -hs.1
  · have hd := ((ha.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id (x ν)).const_mul (Q ν))).add_const (ν*Complex.log (Q ν))).sub_const
        (sourcePhaseConstant S x Q ν)
    have hder : HasDerivAt (fun z : ℂ => sourcePhaseResidual S x Q z ν) 0 (x ν) := by
      convert hd using 1 <;> simp only [sourcePhaseResidual,Pi.sub_def,id_eq,hs.2,mul_one,sub_self]
    exact hder.deriv
  · dsimp [sourceForwardPhase]
    simp only [sub_self,zero_mul,add_zero]
    rw [hs.2]
    exact hs.1

lemma source_residual_integral_factorization (S x Q : ℂ → ℂ)
    (hS : AnalyticAt ℂ S 0) (hx : AnalyticAt ℂ x 0) (hx0 : x 0 = 0)
    (hsad : ∀ᶠ ν : ℂ in 𝓝 0, x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν)) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 0,
      sourcePhaseResidual S x Q v.1 v.2 = (v.1-x v.2)^2*sourceSecondIntegral S x v := by
  have ht : Tendsto (fun v : ℂ × ℂ => v.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt.tendsto
  filter_upwards [sourceSecondIntegral_remainder S x hS hx hx0,ht.eventually hsad] with v hv hs
  dsimp [sourcePhaseResidual,sourcePhaseConstant]
  rw [hs.2]
  linear_combination hv-hs.1

lemma source_forward_origin_derivative (S x Q : ℂ → ℂ) (η : ℂ × ℂ → ℂ)
    (hS : AnalyticAt ℂ S 0)
    (he : ∀ᶠ z : ℂ in 𝓝 0, sourceForwardPhase x Q η (z,0) = S z-S 0) :
    deriv (fun z : ℂ => sourceForwardPhase x Q η (z,0)) 0 = deriv S 0 := by
  have hfg : (fun z : ℂ => sourceForwardPhase x Q η (z,0)) =ᶠ[𝓝 0] (fun z => S z-S 0) := he
  rw [hfg.deriv_eq]
  exact (hS.differentiableAt.hasDerivAt.sub_const (S 0)).deriv

end WP.Analysis.V5
