import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.ZeroAndBound
import Papers.WP.Proof.Analysis.ChainParameterProfile
import Papers.WP.Proof.Volumes.PoissonLeadingDiagonal

/-! The literal nonsimple planar functional from v5 appN83–95. The SAME
bordered family M supplies its actual WP-point integrand. No boundedness,
continuity, limiting law or new geometric result is a definition field. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral Set MeasureTheory

/-- The actual UNNORMALIZED I_H, extended by zero outside positive physical
boundary lengths. The primitive catalogue is unoriented, so its single
sinh denominator equals the source's both-oriented sum with denominator 2. -/
def rawFibre {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (a k : ℕ) (hs : Stable 0 (a+k)) (L : Fin k → ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  if hL : ∀ i, 0<L i then
    ∫ X, huangFillingOrbital (M.realize 0 a k hs L hL X) f T
      ∂G.wpMeasure 0 (a+k) (carrierBoundaryLengths a L)
  else 0

/-- Integer exponent, including the stable three-ended case. No division by
WP volume occurs in this source normalization. -/
def normalizedFibre {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (a k : ℕ) (hs : Stable 0 (a+k)) (L : Fin k → ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3))*rawFibre M a k hs L f T

/-- The source bracket and physical Jacobian. The max extension is only
outside the positive orthant, where rawFibre is zero; it makes no replacement
of any positive physical length. -/
def capWeight (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) {k : ℕ} (L : Fin k → ℝ) : ℝ :=
  (∑ j : Fin k, boundaryFactor (densityY lam) (max (L j) 0) *
    ∏ i ∈ Finset.univ.erase j,
      (WP.Task2.CoefficientsWindows.planarCapSeries P G (max (L i) 0)
        (XR (densityY lam))).re) * ∏ i, L i

/-- The a=0 case retains x^(-1). All factorials and P^k remain literal. -/
def typeFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (a k : ℕ) (hs : Stable 0 (a+k)) (lam : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (lam * (XR (densityY lam))^((a : ℤ)-1) /
      ((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k)) *
    ∫ L : Fin k → ℝ, normalizedFibre M a k hs L f T * capWeight P G lam L

/-- One literal stable (a,k) summand, zero only outside the source index
range. No geometric support or density bound is inserted into the index. -/
def typeContribution {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (q : ℕ×ℕ)
    (lam : ℝ) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  if h : Stable 0 (q.1+q.2) ∧ 1≤q.2 then
    typeFunctional M q.1 q.2 h.1 lam f T else 0

/-- Every stable planar carrier type, k>=1, is included. The finite support
in (a,k) is a theorem, not an artificial finite truncation of this definition. -/
def nonsimpleFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (lam : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑' q : ℕ × ℕ, typeContribution M q lam f T

end WP.V5.Stage1.NonsimpleFunctional
