import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.FiniteCoefficientError
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.Identification

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External WP.V5.Spectral.RetainedProof Set MeasureTheory Finset Real Filter
open WP.V5.Spectral.RawFollowup
open WP.V5.Spectral.CoefficientIdentification WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.DirectLimitIdentification
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology


theorem actual_canonical_orbital_allE {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      (∀x:ℝ,0 ≤ x → orderedSeparatingTail G g n (R+1) x ≤ E*exp x) →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n R f T ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨C,hC,hmain⟩:=actual_finite_orbital_allE G H A Bsrc Wsrc Dsrc
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
  have hh:=hmain g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
  have he:∑j∈Icc 1 R,actualFiniteOrbitalCoefficient G A n R j f T/(g:ℝ)^j =
      ∑j∈Icc 1 R,huangCanonicalCoefficients G H A j n f/(g:ℝ)^j:=by
    apply sum_congr rfl
    intro j hj
    rw [actual_finite_coefficient_eq_canonical G H A Bsrc Wsrc Dsrc n R j f T B (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hf]
  rw [he] at hh
  exact hh

end WP.V5.Spectral.NormalBorderedRetained
