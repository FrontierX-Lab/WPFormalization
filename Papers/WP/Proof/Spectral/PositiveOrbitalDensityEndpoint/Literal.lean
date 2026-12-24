import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Definitions

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
open scoped BigOperators
universe u v w
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.V5.Spectral WP.Task2.CoefficientsWindows Set MeasureTheory Filter
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)

lemma criticalTypeFunctional_eq_source (a k : ℕ) (hs : Stable 0 (a+k))
    (f : ℝ→ℝ) (T : ℝ) :
    criticalTypeFunctional M a k hs f T=
      (xCritical^((a : ℤ)-1)/((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k))*
        ∫L : Fin k→ℝ in {L | ∀i,0<L i},NonsimpleFunctional.normalizedFibre M a k hs L f T*
          ((∑j : Fin k,boundaryFactor y₀ (L j)*
            ∏i∈Finset.univ.erase j,(planarCapSeries P G (L i) xCritical).re)*∏i,L i) := by
  unfold criticalTypeFunctional
  congr 1
  have hz : ∀L : Fin k→ℝ,L∉{L | ∀i,0<L i} →
      NonsimpleFunctional.normalizedFibre M a k hs L f T*criticalCapWeight P G L=0 := by
    intro L hL
    rw [NonsimpleFunctional.normalizedFibre,
      NonsimpleFunctional.rawFibre_zero_nonpositive M a k hs L f T hL,mul_zero,zero_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae
  have hm : MeasurableSet {L : Fin k→ℝ | ∀i,0<L i} := by
    have he : {L : Fin k→ℝ | ∀i,0<L i}=⋂i : Fin k,{L : Fin k→ℝ | 0<L i} := by ext L;simp
    rw [he]
    exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))
  filter_upwards [ae_restrict_mem hm] with L hL
  rw [criticalCapWeight_eq_source P G L hL]

/-- Exactly the paper's divide-by-lambda and x=x_c,Y=y_0 prescription.
The physical I_H, integer a-1 exponent, factorials and Jacobian are unchanged. -/
theorem criticalOrbitalFunctional_eq_source (f : ℝ→ℝ) (T : ℝ) :
    criticalOrbitalFunctional M f T=
      1/((2*Real.pi^2)*xCritical)*(∫L in Ioi (0 : ℝ),criticalSimpleIntegrand P G f L)+
      ∑'q : ℕ×ℕ,if hs : Stable 0 (q.1+q.2) ∧ 1≤q.2 then
        (xCritical^((q.1 : ℤ)-1)/((q.1.factorial : ℝ)*(q.2.factorial : ℝ)*(2*Real.pi^2)^q.2))*
          ∫L : Fin q.2→ℝ in {L | ∀i,0<L i},NonsimpleFunctional.normalizedFibre M q.1 q.2 hs.1 L f T*
            ((∑j : Fin q.2,boundaryFactor y₀ (L j)*
              ∏i∈Finset.univ.erase j,(planarCapSeries P G (L i) xCritical).re)*∏i,L i)
      else 0 := by
  unfold criticalOrbitalFunctional criticalSimpleFunctional criticalNonsimpleFunctional
  congr 1
  apply tsum_congr
  intro q
  unfold criticalTypeContribution
  split_ifs with h
  · exact criticalTypeFunctional_eq_source M q.1 q.2 h.1 f T
  · rfl

lemma criticalTypeFunctional_cutoff_independent (a k : ℕ) (hs : Stable 0 (a+k))
    (f : ℝ→ℝ) (T U : ℝ) (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    criticalTypeFunctional M a k hs f T=criticalTypeFunctional M a k hs f U := by
  unfold criticalTypeFunctional
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun L=>congrArg (fun x : ℝ=>x*criticalCapWeight P G L)
    (NonsimpleFunctional.normalizedFibre_cutoff_independent M a k hs L f T U hfT hfU))

lemma criticalOrbitalFunctional_cutoff_independent (f : ℝ→ℝ) (T U : ℝ)
    (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    criticalOrbitalFunctional M f T=criticalOrbitalFunctional M f U := by
  unfold criticalOrbitalFunctional criticalNonsimpleFunctional
  congr 1
  apply tsum_congr
  intro q
  unfold criticalTypeContribution
  split_ifs with h
  · exact criticalTypeFunctional_cutoff_independent M q.1 q.2 h.1 f T U hfT hfU
  · rfl

end WP.V5.Stage1.OrbitalEndpoint
