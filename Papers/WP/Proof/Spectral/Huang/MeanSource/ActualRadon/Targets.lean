import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData

/-! TYPE-only precise prior-source proposals. No theorem, inhabitant, axiom or
admission is provided. Root77a does not license either proposal. The source
is the independently published fixed-cusp Huang3.11 and6.11, not a v5 critical
mean or count assertion. Normal SAME G/H/A/B/W/D remain explicit.
The weighted extension is independently characterized by actual kappa and its
finite jet bound, and has already been constructed by an OWN dyadic proof. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ActualRadonTargets
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanSource Polynomial

/-- The j=1 component of full Huang3.11. This is all nonnegative integer cusp
counts, for the independent actual expectation-limit coefficient on every
original supported real even Borel test. It is not a growing-cusp remainder. -/
def actual_source_first_correction_polynomial_target {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (_D : ClassicalBorderedWPSource W A.bordered) : Prop :=
  ∀ f : HuangTestSpace, ∃ p : Polynomial ℝ, p.natDegree ≤ 2 ∧ ∀ n : ℕ,
    p.eval (n : ℝ)=huangCanonicalCoefficients G H A 1 n f

/-- The eta2 part of full Huang6.11 for EVERY finite-order extension of the
specified actual polynomial data. The measure is a conclusion. It is Radon
only on (1,infinity), may charge a, and is not assigned an arbitrary desired
critical limiting law. V keeps precisely E, including its harmless n=0 data. -/
def actual_source_radon_target {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (_D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (E : ActualWeightedExtension G H A b) : Prop :=
  ∃ V : ActualExceptionalRealization G H A b, V.extension=E

end WP.V5.Spectral.ActualRadonTargets
