import Papers.WP.Proof.Spectral.Huang.Classical.HuangTraceScalars
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects

/-! Uninhabited TYPE-only source targets. No old admission is reclassified or
used to inhabit a target. B/W already tie the full trace to the SAME complete
surface, full area, actual primitive catalogue and labelled width-one cusps. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ActualTraceReview
open WP.External WP.V5.Local.WPSource DetectorProof CriticalMeanProof
open Set MeasureTheory Real Polynomial
variable {P : WP.PsiTheory}

def exactRemovedTraceTarget (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) : Prop :=
  ∀ (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q)
    (p : Polynomial ℝ), (Polynomial.X*p).natDegree ≤ Q →
    ∀ X0 : G.Moduli g n (fun _=>0),
      actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X0 b Q p d.length =
        (surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p+
        (n:ℝ)*parabolicTerm b p d.length Q+
        huangPrimitiveOrbital H X0 (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*d.length)-
        (1-(n:ℝ)/(surfaceArea g n*truncationHeight d.length Q))*(Polynomial.X*p).eval (huangMultiplierA b)

def deterministicTraceScalarsTarget : Prop :=
  ∀ (b : HuangBump) (L : ℝ), 1 ≤ L →
    (∃ B:ℝ,0 ≤ B ∧ ∀ j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) →
    ∃ I J M : ℝ,0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ M ∧
      ∀ (Q:ℕ) (p:Polynomial ℝ),1 ≤ Q → (Polynomial.X*p).natDegree ≤ Q →
        |identityTerm b p| ≤ I*realPolynomialNorm p ∧
        |parabolicTerm b p L Q| ≤ J*(Q:ℝ)^2*realPolynomialNorm p ∧
        |huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p))-
          (Polynomial.X*p).eval (huangMultiplierA b)| ≤ M*realPolynomialNorm p

def smoothTraceMeasurabilityTarget (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) : Prop :=
  ∀ (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (ξ : ℝ→ℝ),ExceptionalTest ξ →
    ∀ (g n : ℕ) (_hg : 3≤g) (_hn : 1≤n) (L : ℝ),1≤L → ∀ (Q : ℕ),1≤Q →
      Measurable (fun X0:G.Moduli g n (fun _=>0)=>exceptionalStatistic S b X0 (fun x=>x*ξ x)) ∧
      Measurable (fun X0:G.Moduli g n (fun _=>0)=>
        smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X0 b L Q (fun x=>x*ξ x))

def smoothCompressionTarget (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) : Prop :=
  ∀ (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (ξ : ℝ→ℝ),ExceptionalTest ξ →
    ∀ (g n Q : ℕ) (_hg : 3≤g) (_hn : 1≤n),1≤Q →
    ∀ X0:G.Moduli g n (fun _=>0),
      0 ≤ actualTrace A B W g n (by unfold WP.Stable;omega) X0 b Q 1 d.length ∧
      ∀ (p:Polynomial ℝ) (δ:ℝ),0≤δ →
        (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) →
        |smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X0 b d.length Q
          (fun x=>x*ξ x)-actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X0 b Q p d.length| ≤
          δ*actualTrace A B W g n (by unfold WP.Stable;omega) X0 b Q 1 d.length

end WP.V5.Spectral.ActualTraceReview
