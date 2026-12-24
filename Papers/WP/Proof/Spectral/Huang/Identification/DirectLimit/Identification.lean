import Papers.WP.Proof.Spectral.Huang.Identification.DirectLimit.FinitePrefix
import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalRemainder
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalBridge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.DirectLimitIdentification
open WP WP.External RetainedProof CriticalCountProof CoefficientIdentification Filter Finset Real
open scoped _root_.Topology

/-- The actual finite coefficient vector identifies its own literal recursive
expectation limits. Only the already proved genuine fixed-n finite remainder
and actual cutoff independence are used. No original expansion or selected
coefficient family is an input. All original n/R/test scopes are unchanged. -/
theorem actual_finite_coefficient_eq_canonical {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (n R j : ℕ) (f : ℝ→ℝ) (T B : ℝ) (hj : 1≤j) (hjR : j≤R)
    (hf : HuangTest f T B) :
    actualFiniteOrbitalCoefficient G A n R j f T=huangCanonicalCoefficients G H A j n f := by
  obtain ⟨C,hC,g0,hrem⟩ := actual_finite_orbital_fixed_remainder G H A n R f T B hf
  let fs : HuangTestSpace := ofHuangTest f T B hf
  have hcutoff : actualFunctionCutoff f=testCutoff fs := actualFunctionCutoff_on_space fs
  have hs : ∀ x : ℝ,actualFunctionCutoff f < |x| → f x=0 := by
    rw [hcutoff]
    exact (test_valid fs).2.2.2.2.2
  have hcut (i : ℕ) :
      huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f)=
        huangOrbitalExpectation G H (i+3) n f T :=
    orbital_expectation_cutoff_independent G H (i+3) n f _ T hs hf.2.2.2.2.2
  have ha : ∃ C : ℝ,0<C ∧ ∃ G0 : ℕ,∀ i≥G0,0<((i+3:ℕ):ℝ) ∧
      |huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f)-
        ∑k∈range (R+1),finiteOrbitalSeries G A n R f T k/((i+3:ℕ):ℝ)^k|≤
          C/((i+3:ℕ):ℝ)^(R+1) := by
    refine ⟨C,hC,g0,?_⟩
    intro i hi
    rw [hcut]
    exact hrem (i+3) (by omega)
  have he := inverseLimitCoefficient_eq_of_finite_remainder
    (fun i=>huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f))
    (fun i=>((i+3:ℕ):ℝ)) (finiteOrbitalSeries G A n R f T) R shifted_genus_tendsto ha j hjR
  simpa only [finiteOrbitalSeries,ite_eq_right (show j≠0 by omega),
    huangCanonicalCoefficients,actualLimitCoefficients] using he.symm

end WP.V5.Spectral.DirectLimitIdentification
