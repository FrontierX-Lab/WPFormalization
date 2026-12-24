import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource
open Set MeasureTheory Real

/-- Literal f(i sqrt(1/4−λ)), with the source's Fourier convention. -/
def exceptionalMultiplier (b : HuangBump) (ell : ℝ) : ℝ :=
  ∫ u, huangBumpConvolution b u * cosh (sqrt (1/4-ell)*u)

def exceptionalTerm {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (ψ : ℝ → ℝ) (j : ℕ) : ℝ :=
  match S.positiveEigenvalue X j with
  | none => 0
  | some ell => if 0<ell ∧ ell<1/4 then ψ (exceptionalMultiplier b ell) else 0

def exceptionalStatistic {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (ψ : ℝ → ℝ) : ℝ :=
  ∑' j : ℕ, exceptionalTerm S b X ψ j

def expectedExceptionalStatistic {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H) (b : HuangBump)
    (g n : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ X, exceptionalStatistic S b X ψ ∂wpProbability G g n

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B) (S : SpectralGeometry H)
  (R : HuangSpectralRealization G H A S)

/-- The retained squared L² mass of the actual normalized eigenfunction on
precisely the same geometric truncation as actualTrace. No selected weights. -/
def retainedMass (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (L : ℝ) (Q j : ℕ) : ℝ :=
  ∫ p in DetectorProof.truncation A B W g n hs X (DetectorProof.truncationHeight L Q),
    Complex.normSq (R.eigenfunction g n X j p) ∂(A.ambient.model g n X).surface.area

/-- Only the positive exceptional eigenspaces enter. The constant projection
is excluded in the definition; both residual and cuspidal modes remain. -/
def smoothRemovedTrace (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑' j : ℕ, exceptionalTerm S b X ψ j * retainedMass A B W S R g n hs X L Q j

end WP.V5.Spectral.CriticalMeanProof
