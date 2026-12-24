import Papers.WP.Proof.Spectral.Huang.Nonsimple.NonsimpleOrbitalExpansion

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup MeasureTheory Finset Real

/-- The proved full nonsimple expansion joined to the exact all-test orbital
formula for the same G,H,A. The simple term and canonical kappa identification
are deliberately still literal, rather than supplied as a desired premise. -/
theorem actual_nonsimple_expected_error {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |huangOrbitalExpectation G H g n f T-huangSimpleIntegral G g n f-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j f T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨C,hC,hmain⟩ := actual_nonsimple_orbital_expansion G H A
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hdom hN hwhole hE htail
  rw [A.exact_orbital_formula g n hg f T B hf hwhole,add_sub_cancel_left]
  exact hmain g n R f T B E hf hdom hN hE htail

end WP.V5.Spectral.RetainedProof
