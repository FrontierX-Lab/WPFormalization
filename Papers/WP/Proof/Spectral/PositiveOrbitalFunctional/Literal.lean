import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Definitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators
universe u v w
namespace WP.V5.Stage1.PositiveFunctional
open WP WP.External WP.V5.Spectral Set MeasureTheory
open WP.Task2.CoefficientsWindows
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)

/-- Both pieces use x=X(Y_lambda), with the source's 2 Psi(x)=lambda.
There is no switch between lambda and lambda/2 in either physical prefactor. -/
theorem actual_density_normalization (lam : ℝ) (hlam : 0<lam) :
    XR (densityY lam)∈Ioo (0 : ℝ) xCritical ∧
      2*WP.Psi (XR (densityY lam))=lam := by
  have hs:=WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)
  have he : 2*(lam/2)=lam := by ring
  rw [he] at hs
  exact ⟨hs.1,by rw [hs.2];ring⟩

/-- Exact BOTH-term paper formula, with lambda/(P*x) in the simple term
and lambda*x^(a-1)/(a!k!P^k) in every nonsimple type, including a=0.
The unnormalized actual I_H remains inside normalizedFibre=P^(-(a+k-3))*I_H. -/
theorem orbitalFunctional_eq_source (lam : ℝ) (f : ℝ→ℝ) (T : ℝ) :
    orbitalFunctional M lam f T =
      lam/((2*Real.pi^2)*XR (densityY lam))*
        (∫L in Ioi (0 : ℝ),SimpleFunctional.sourceIntegrand P G lam f L) +
      ∑'q : ℕ×ℕ,if hs : Stable 0 (q.1+q.2) ∧ 1≤q.2 then
        (lam*(XR (densityY lam))^((q.1 : ℤ)-1)/
          ((q.1.factorial : ℝ)*(q.2.factorial : ℝ)*(2*Real.pi^2)^q.2))*
          ∫L : Fin q.2→ℝ in {L | ∀i,0<L i},
            NonsimpleFunctional.normalizedFibre M q.1 q.2 hs.1 L f T*
              ((∑j : Fin q.2,boundaryFactor (densityY lam) (L j)*
                ∏i∈Finset.univ.erase j,
                  (planarCapSeries P G (L i) (XR (densityY lam))).re)*∏i,L i)
      else 0 := by
  unfold orbitalFunctional
  rw [SimpleFunctional.fullLimit_eq_source]
  congr 1
  unfold NonsimpleFunctional.nonsimpleFunctional
  apply tsum_congr
  intro q
  unfold NonsimpleFunctional.typeContribution
  split_ifs with h
  · exact NonsimpleFunctional.typeFunctional_eq_source M q.1 q.2 h.1 lam f T
  · rfl

/-- A support cutoff is not additional mathematical data of the source Ω. -/
theorem orbitalFunctional_cutoff_independent (lam : ℝ) (f : ℝ→ℝ) (T U : ℝ)
    (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    orbitalFunctional M lam f T=orbitalFunctional M lam f U := by
  unfold orbitalFunctional
  rw [NonsimpleFunctional.nonsimpleFunctional_cutoff_independent M lam f T U hfT hfU]

end WP.V5.Stage1.PositiveFunctional
