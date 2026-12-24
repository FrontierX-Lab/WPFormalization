import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects

/-! Normal actual pointwise trace/compression targets. No theorem inhabitant,
new classical assumption, statistical estimate or WP limit is introduced. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Spectral DetectorProof CriticalMeanProof Set MeasureTheory Real Polynomial
variable {P : WP.PsiTheory}

def exactRemovedTraceTarget (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : WP.V5.Local.Joint.SourceBundle A hc)
    (W : ClassicalWPSource B) : Prop :=
  ∀ (b : HuangBump) (L K:ℝ) (_hL:1≤L) (_hK:0≤K)
    (_ht:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) K)
    (g n Q : ℕ) (hs : WP.Stable g n) (_hn : 3 ≤ n) (_hQ : 1 ≤ Q)
    (p : Polynomial ℝ), (Polynomial.X*p).natDegree ≤ Q →
    ∀ X0 : G.Moduli g n (fun _=>0),
      actualRemovedTrace A B W g n hs X0 b Q p L =
        (surfaceArea g n-(n:ℝ)/truncationHeight L Q)*identityTerm b p+
        (n:ℝ)*parabolicTerm b p L Q+
        huangPrimitiveOrbital H X0 (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)-
        (1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q))*(Polynomial.X*p).eval (huangMultiplierA b)

def smoothCompressionTarget (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : WP.V5.Local.Joint.SourceBundle A hc)
    (W : ClassicalWPSource B) : Prop :=
  ∀ (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (b : HuangBump) (L K:ℝ) (_hL:1≤L) (_hK:0≤K)
    (_ht:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) K)
    (ξ : ℝ→ℝ),ExceptionalTest ξ →
    ∀ (g n Q : ℕ) (hs : WP.Stable g n) (_hn : 3≤ n),1≤ Q →
    ∀ X0:G.Moduli g n (fun _=>0),
      0 ≤ actualTrace A B W g n hs X0 b Q 1 L ∧
      ∀ (p:Polynomial ℝ) (δ:ℝ),0≤δ →
        (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) →
        |smoothRemovedTrace A B W S R g n hs X0 b L Q
          (fun x=>x*ξ x)-actualRemovedTrace A B W g n hs X0 b Q p L| ≤
          δ*actualTrace A B W g n hs X0 b Q 1 L

/-- The existing normalized-eigenfunction tail scope, with the same actual
surface and width-one cusp tails. No spectral statistics or WP expectation. -/
def normalizedRetainedTailTarget (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : WP.V5.Local.Joint.SourceBundle A hc) (W : ClassicalWPSource B) : Prop :=
  ∀ (g n : ℕ) (hs : WP.Stable g n), 1≤n → ∀ X : G.Moduli g n (fun _=>0),
    ∀ (L ε ell : ℝ) (Q : ℕ), 1≤L → 1≤Q → 0<ε →
    ∀ φ : (A.model g n X).surface.Point→ℂ,
      HyperbolicL2Eigenfunction (A.model g n X).surface φ ell →
      0<ell → ell≤1/4-ε →
      (∫p,Complex.normSq (φ p) ∂(A.model g n X).surface.area)=1 →
      1-sourceRetainedMass A B W g n hs X L Q φ ≤ exp (-(2*sqrt ε*L)*(Q:ℝ))

end WP.V5.AmbientSpectral
