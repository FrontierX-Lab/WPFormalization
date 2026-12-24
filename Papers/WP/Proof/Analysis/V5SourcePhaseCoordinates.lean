import Papers.WP.Proof.Analysis.V5SourcePhaseLocalConditions

noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology

lemma exists_source_phase_coordinates_germ (S : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hS0 : S 0 = 0) (hspos : 0 < (deriv S 0).re) :
    ∃ x Q : ℂ → ℂ, ∃ η Z : ℂ × ℂ → ℂ,
      AnalyticAt ℂ x 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ η 0 ∧ AnalyticAt ℂ Z 0 ∧
      AnalyticAt ℂ (sourceSecondIntegral S x) 0 ∧
      x 0 = 0 ∧ deriv x 0 = (deriv S 0)⁻¹ ∧ Q 0 = deriv S 0 ∧ η 0 = iteratedDeriv 2 S 0/2 ∧
      (∀ᶠ ν : ℂ in 𝓝 0,
        x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν) ∧ Q ν ≠ 0 ∧
        (ν ≠ 0 → Q ν = ν/x ν) ∧
        sourcePhaseResidual S x Q (x ν) ν = 0 ∧
        deriv (fun z => sourcePhaseResidual S x Q z ν) (x ν) = 0 ∧
        sourceForwardPhase x Q η (x ν,ν) = ν) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0,
        sourcePhaseResidual S x Q v.1 v.2 = (v.1-x v.2)^2*sourceSecondIntegral S x v ∧
        Summable (sourceEtaTail x Q v (η v)) ∧ sourceEtaEquation S x Q v (η v) = 0) ∧
      AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => sourceEtaEquation S x Q v.1 v.2)
        ((0,0),iteratedDeriv 2 S 0/2) ∧
      sourceEtaEquation S x Q (0,0) (iteratedDeriv 2 S 0/2) = 0 ∧
      deriv (fun e : ℂ => sourceEtaEquation S x Q (0,0) e) (iteratedDeriv 2 S 0/2) = -1 ∧
      deriv (fun z : ℂ => sourceForwardPhase x Q η (z,0)) 0 = deriv S 0 ∧
      (∀ᶠ z : ℂ in 𝓝 0, sourceForwardPhase x Q η (z,0) = S z) ∧
      (∀ᶠ ν : ℂ in 𝓝 0, Z (0,ν) = 0 ∧ Z (ν,ν) = x ν) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0,
        sourceForwardPhase x Q η (Z v,v.2) = v.1 ∧ phaseQuotient Z v.1 v.2 ≠ 0 ∧
        S (Z v)-v.1-v.2*Complex.log (phaseQuotient Z v.1 v.2) = sourcePhaseConstant S x Q v.2) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0, Z (sourceForwardPhase x Q η v,v.2) = v.1) := by
  obtain ⟨x,Q,η,Y,q,hx,hQ,hη,hY,hq,hx0,hxd,hQ0,hη0,hY0,hsad,hηSource,hInv,hBack,hZero,hPhase⟩ :=
    exists_source_phase_germ S hS hspos
  let swap : ℂ × ℂ → ℂ × ℂ := fun v => (v.2,v.1)
  let Z : ℂ × ℂ → ℂ := fun v => Y (swap v)
  have hswap : AnalyticAt ℂ swap 0 := analyticAt_snd.prod analyticAt_fst
  have hZ : AnalyticAt ℂ Z 0 := by
    have hY' : AnalyticAt ℂ Y (swap 0) := by simpa only [swap,Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero] using hY
    exact hY'.comp (f := swap) hswap
  have hsad' : ∀ᶠ ν : ℂ in 𝓝 0, x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν) := by
    filter_upwards [hsad] with ν hν
    exact ⟨hν.1,hν.2.1⟩
  have hQne : Q 0 ≠ 0 := by rw [hQ0]; intro he; rw [he,Complex.zero_re] at hspos; exact (lt_irrefl _ hspos)
  have hlocal := source_saddle_residual_conditions S x Q η hS hx hQ hx0 hQne hsad'
  have hfactor := source_residual_integral_factorization S x Q hS hx hx0 hsad'
  have hswapT : Tendsto swap (𝓝 0) (𝓝 (0:ℂ × ℂ)) := by
    simpa only [swap,Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero] using hswap.continuousAt.tendsto
  refine ⟨x,Q,η,Z,hx,hQ,hη,hZ,sourceSecondIntegral_analytic S x hS hx hx0,
    hx0,hxd,hQ0,hη0,?_,?_,sourceEtaEquation_analytic S x Q hS hx hQ hx0 hQne,
    sourceEtaEquation_zero S x Q hx0,sourceEtaEquation_derivative S x Q,
    source_forward_origin_derivative S x Q η hS hZero,?_,?_,?_,?_⟩
  · filter_upwards [hsad,hlocal] with ν hs hl
    exact ⟨hs.1,hs.2.1,hl.1,hs.2.2.1,hl.2.1,hl.2.2.1,hl.2.2.2⟩
  · filter_upwards [hfactor,hηSource] with v hf he
    exact ⟨hf,he⟩
  · simpa only [hS0,sub_zero] using hZero
  · filter_upwards [hsad] with ν hν
    exact ⟨hν.2.2.2.1,hν.2.2.2.2⟩
  · filter_upwards [hswapT.eventually hInv,hswapT.eventually hPhase] with v hi hp
    have hqeq : phaseQuotient Z v.1 v.2 = q (swap v) := hp.2.2.1.symm
    refine ⟨hi,?_,?_⟩
    · rw [hqeq]
      exact hp.1
    · rw [hqeq]
      exact hp.2.2.2
  · exact hBack

end WP.Analysis.V5
