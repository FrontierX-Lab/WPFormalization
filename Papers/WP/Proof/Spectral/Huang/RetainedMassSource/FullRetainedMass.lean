import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.NormalizedMassBasic
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.NormalizedRetainedMassClassical

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedMassSource
open WP WP.External WP.V5.Local.WPSource MeasureTheory Real

/-- The full source retained-mass statement for EVERY unit L2 eigenfunction.
The only admitted step is exactly the independently published Lemma6.5 tail
estimate. Integral well-definedness and both unit-mass bounds are proved. -/
theorem source_retained_mass_complete {P:PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (g n:ℕ)(hs:WP.Stable g n)(hn:1 ≤ n)(X:G.Moduli g n (fun _=>0))
    (L ε ell:ℝ)(Q:ℕ)(hL:1 ≤ L)(hQ:1 ≤ Q)(hε:0 < ε)
    (φ:(A.ambient.model g n X).surface.Point→ℂ)
    (heig:HyperbolicL2Eigenfunction (A.ambient.model g n X).surface φ ell)
    (hell0:0 < ell)(hell:ell ≤ 1/4-ε)
    (hunit:(∫p,Complex.normSq (φ p) ∂(A.ambient.model g n X).surface.area)=1) :
    Integrable (fun p=>Complex.normSq (φ p)) (A.ambient.model g n X).surface.area ∧
      0 ≤ sourceRetainedMass A B W g n hs X L Q φ ∧
      sourceRetainedMass A B W g n hs X L Q φ ≤ 1 ∧
      1-exp (-(2*sqrt ε*L)*(Q:ℝ)) ≤ sourceRetainedMass A B W g n hs X L Q φ := by
  have hint := normSq_integrable_of_memLp (A.ambient.model g n X).surface.area φ heig.1
  have hm := restricted_unit_mass (A.ambient.model g n X).surface.area φ
    (DetectorProof.truncation A B W g n hs X (DetectorProof.truncationHeight L Q)) heig.1 hunit
  have htail := normalized_eigenfunction_retained_tail A B W g n hs hn X L ε ell Q hL hQ hε φ heig hell0 hell hunit
  exact ⟨hint,hm.1,hm.2,by linarith⟩

end WP.V5.Spectral.RetainedMassSource
