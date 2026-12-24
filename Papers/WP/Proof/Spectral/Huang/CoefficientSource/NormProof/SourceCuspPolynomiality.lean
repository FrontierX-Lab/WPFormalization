import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualSupplierTargets

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Polynomial

/-- The degree and evaluation portion of Huang v1, Theorem 3.11, on the common
marked and bordered WP source. The sequence includes every nonnegative cusp count. -/
def SourceCuspPolynomiality {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (_D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ f : HuangTestSpace, ∃ q : Polynomial ℝ,
    q.natDegree ≤ j + 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) = huangCanonicalCoefficients G H A j n f

end WP.V5.Spectral.ZeroCuspTransfer
