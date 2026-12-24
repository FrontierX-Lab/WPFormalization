import Papers.WP.Proof.Spectral.Huang.CoefficientSource.MomentSeriesAlgebra
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalData
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientComposite
open WP WP.External WP.V5.Spectral.CriticalCountProof Finset

/-- Exact source omega_j,n(x^t), in the literal convolution test dictionary.
Order one is the leading integral and higher orders use the independently
defined actual kappa family at index j-1. -/
def sourceMomentCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)(b:HuangBump)
    (n t j:ℕ) : ℝ := shiftedMomentCoefficient (huangLeadingOrbital (huangConvolutionTest b t))
      (fun i=>huangCanonicalCoefficients G H A i n (huangConvolutionTest b t)) j

/-- Huang Proposition3.6 at the same actual expectation and coefficient family.
This is a target PROP; no inhabitant or moment estimate is a data field. -/
def SourceGeometricMoments {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)(b:HuangBump)
    (L:ℝ)(c:ℕ) : Prop :=
  ∀g n q t:ℕ,1 ≤ t → t<q →
    (((c*q*(n+1):ℕ):ℝ)^c ≤ g) →
    |huangOrbitalExpectation G H g n (huangConvolutionTest b t) ((t:ℝ)*L)/(g:ℝ)-
      ∑j∈Icc 1 (q-1),sourceMomentCoefficient G H A b n t j/(g:ℝ)^j| ≤
      (((c*q*(n+1):ℕ):ℝ)^(c*q))/(g:ℝ)^q
end WP.V5.Spectral.CoefficientComposite
