import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalBridge
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm

/-! TYPE-only ordinary-source candidates. No inhabitant, theorem proof,
existence instance or admission is supplied. The two old weak universal
supplier statements remain unchanged and separately pending.

Huang2611.01477v1 Theorem4.8 pp37–38 and Lemma6.7 p52. The actual kappa
family is defined by literal inverse-genus limits of the SAME G/H orbital
expectation, independently of any deferred expansion-existence theorem.
B/W/D identify that same ambient source and its positive-boundary native
family with the actual marked/FN source; no desired estimate is a field. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ActualSupplierTargets
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof

/-- The original additive-threshold expansion, with kappa fixed independently
of any existence-proof selector. R,n≥0, every bounded real even Borel test,
all support sizes and the exact original error are in OriginalOrbitalExpansion.
Only a uniform expansion constant is existentially quantified. -/
def actual_source_expansion_target {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (_D : ClassicalBorderedWPSource W A.bordered) : Prop :=
  ∃ C : ℕ, 8 ≤ C ∧
    OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C

/-- The independent actual coefficient-norm candidate. Index i corresponds
to Huang omega_i=kappa_(i-1). The norm is exactly N*(X*p)=sup_[0,a]|p|.
All i≥2,Q,n≥1 are retained, including i>Q; no genus restriction is added. -/
def actual_source_coefficient_norm_target {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (_D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) : Prop :=
  ∃ C₀ D₀ : ℕ, 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
    ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q → 1 ≤ n →
      (Polynomial.X*p).natDegree ≤ Q →
      |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1 : ℝ)^i * (((C₀*(Q+i) : ℕ) : ℝ)^(D₀*i)) * huangPolynomialNorm b p

end WP.V5.Spectral.ActualSupplierTargets
