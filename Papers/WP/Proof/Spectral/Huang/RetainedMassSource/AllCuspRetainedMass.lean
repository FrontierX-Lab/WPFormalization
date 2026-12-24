import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.FullRetainedMass

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedMassSource
open WP WP.External WP.V5.Local.WPSource Set MeasureTheory Real

/-- For zero ACTUAL source cusp labels the same geometric truncation removes
no points. This is a definition-level fact, at every height. -/
theorem zero_cusp_truncation {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (g:ℕ)(hs:WP.Stable g 0)(X:G.Moduli g 0 (fun _=>0))(Y:ℝ) :
    DetectorProof.truncation A B W g 0 hs X Y=univ := by
  apply Set.eq_univ_of_forall
  intro p
  change ∀j:Fin 0,∀x y:ℝ,∀hy:0 < y,Y<y → _
  intro j
  exact Fin.elim0 j

/-- A unit L2 function retains exactly all its mass when n=0. No eigenbasis,
PDE, lower eigenvalue bound or classical cusp estimate is used. -/
theorem zero_cusp_retained_mass {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (g:ℕ)(hs:WP.Stable g 0)(X:G.Moduli g 0 (fun _=>0))(L:ℝ)(Q:ℕ)
    (φ:(A.ambient.model g 0 X).surface.Point→ℂ)
    (hunit:(∫p,Complex.normSq (φ p) ∂(A.ambient.model g 0 X).surface.area)=1) :
    sourceRetainedMass A B W g 0 hs X L Q φ=1 := by
  change (∫p in DetectorProof.truncation A B W g 0 hs X (DetectorProof.truncationHeight L Q),
    Complex.normSq (φ p) ∂(A.ambient.model g 0 X).surface.area)=1
  have heq := congrArg
    (fun s:Set (A.ambient.model g 0 X).surface.Point=>
      ∫p in s,Complex.normSq (φ p) ∂(A.ambient.model g 0 X).surface.area)
    (zero_cusp_truncation A B W g hs X (DetectorProof.truncationHeight L Q))
  exact heq.trans ((setIntegral_univ :
    (∫p in univ,Complex.normSq (φ p) ∂(A.ambient.model g 0 X).surface.area)=
      (∫p,Complex.normSq (φ p) ∂(A.ambient.model g 0 X).surface.area)).trans hunit)

/-- The retained-mass bound for every cusp count, including the closed
case where the literal truncation is the whole surface. The endpoint
1/4 − ε and residual eigenfunctions are included. -/
theorem source_retained_mass_all_cusps {P:PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))
    (L ε ell:ℝ)(Q:ℕ)(hL:1 ≤ L)(hQ:1 ≤ Q)(hε:0 < ε)
    (φ:(A.ambient.model g n X).surface.Point→ℂ)
    (heig:HyperbolicL2Eigenfunction (A.ambient.model g n X).surface φ ell)
    (hell0:0 < ell)(hell:ell ≤ 1/4-ε)
    (hunit:(∫p,Complex.normSq (φ p) ∂(A.ambient.model g n X).surface.area)=1) :
    Integrable (fun p=>Complex.normSq (φ p)) (A.ambient.model g n X).surface.area ∧
      0 ≤ sourceRetainedMass A B W g n hs X L Q φ ∧
      sourceRetainedMass A B W g n hs X L Q φ ≤ 1 ∧
      1-exp (-(2*sqrt ε*L)*(Q:ℝ)) ≤ sourceRetainedMass A B W g n hs X L Q φ := by
  by_cases hn:1 ≤ n
  · exact source_retained_mass_complete A B W g n hs hn X L ε ell Q hL hQ hε φ heig hell0 hell hunit
  · have hn0:n=0 := by omega
    subst n
    have hm := zero_cusp_retained_mass A B W g hs X L Q φ hunit
    refine ⟨normSq_integrable_of_memLp _ φ heig.1,?_,le_of_eq hm,?_⟩
    · exact (by norm_num : (0:ℝ) ≤ 1).trans_eq hm.symm
    · exact (sub_le_self 1 (exp_pos (-(2*sqrt ε*L)*(Q:ℝ))).le).trans_eq hm.symm

end WP.V5.Spectral.RetainedMassSource
