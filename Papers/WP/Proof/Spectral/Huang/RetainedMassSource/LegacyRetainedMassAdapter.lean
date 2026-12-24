import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.FullRetainedMass

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedMassSource
open WP.External WP.V5.Local.WPSource MeasureTheory Real CriticalMeanProof

/-- A proved replacement for the EXACT complete legacy basis-specific type.
The proof uses the arbitrary-eigenfunction theorem, equation and actual inner
normalization; it never invokes the legacy admitted retained-mass theorem. -/
theorem eigen_retained_mass_proved {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (S:SpectralGeometry H)(R:HuangSpectralRealization G H A S)
    (g n Q:ℕ)(hg:3 ≤ g)(hn:1 ≤ n)(hQ:1 ≤ Q)
    (X:G.Moduli g n (fun _=>0))(L ε ell:ℝ)(hL:1 ≤ L)
    (hε:0 < ε)(hεq:ε < 1/4)(j:ℕ)
    (hj:S.positiveEigenvalue X j=some ell)(hell:ell ≤ 1/4-ε) :
    0 ≤ retainedMass A B W S R g n (by unfold WP.Stable;omega) X L Q j ∧
      retainedMass A B W S R g n (by unfold WP.Stable;omega) X L Q j ≤ 1 ∧
      1-retainedMass A B W S R g n (by unfold WP.Stable;omega) X L Q j ≤
        exp (-(2*sqrt ε*L)*(Q:ℝ)) := by
  -- The original explicit upper bound is retained verbatim in the type;
  -- positivity of ell already makes it redundant for the stronger source fact.
  have _legacyEpsilonUpper := hεq
  have hinner := R.orthonormal g n X j j ell ell hj hj
  simp only [ite_true] at hinner
  rw [integral_inner_self_eq_normSq] at hinner
  have hunit:(∫p,Complex.normSq (R.eigenfunction g n X j p)
      ∂(A.ambient.model g n X).surface.area)=1 := by exact_mod_cast hinner
  have hm := source_retained_mass_complete A B W g n (by unfold WP.Stable;omega) hn X
    L ε ell Q hL hQ hε (R.eigenfunction g n X j) (R.equation g n X j ell hj)
    (S.positive X j ell hj) hell hunit
  change 0 ≤ sourceRetainedMass A B W g n _ X L Q (R.eigenfunction g n X j) ∧
    sourceRetainedMass A B W g n _ X L Q (R.eigenfunction g n X j) ≤ 1 ∧
    1-sourceRetainedMass A B W g n _ X L Q (R.eigenfunction g n X j) ≤ _
  exact ⟨hm.2.1,hm.2.2.1,by linarith [hm.2.2.2]⟩

end WP.V5.Spectral.RetainedMassSource
