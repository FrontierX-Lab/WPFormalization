import Papers.WP.Proof.Spectral.Huang.AmbientSource.GeometricTrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.Realization
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects

/-! Literal SAME surface/cusp truncation and spectral compression with only
normal Ambient parameters. Legacy values specialize by rfl. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Spectral Set MeasureTheory Real Polynomial
open DetectorProof
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
 {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)

def truncation (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (Y : ℝ) : Set (A.model g n X).surface.Point :=
  sourceCutoffSet A B W g n hs X Y

def actualTrace (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  geometricCutoffTrace A B W g n hs X b Q p L

def actualRemovedTrace (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  actualTrace A B W g n hs X b Q p L-
    (1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q))*(Polynomial.X*p).eval (huangMultiplierA b)

def sourceRetainedMass (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (L : ℝ) (Q : ℕ) (φ : (A.model g n X).surface.Point→ℂ) : ℝ :=
  ∫p in truncation A B W g n hs X (truncationHeight L Q),
    Complex.normSq (φ p) ∂(A.model g n X).surface.area

def retainedMass {S : SpectralGeometry H} (R : AmbientSpectralRealization A S) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (L : ℝ) (Q j : ℕ) : ℝ :=
  ∫p in truncation A B W g n hs X (truncationHeight L Q),
    Complex.normSq (R.eigenfunction g n X j p) ∂(A.model g n X).surface.area

def smoothRemovedTrace (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ∑'j:ℕ, CriticalMeanProof.exceptionalTerm S b X ψ j * retainedMass A B W R g n hs X L Q j

section Legacy
variable (C : HuangCarrierGeometry G H)
 (BC : SourceBundle C.ambient C.complete_domain) (WC : ClassicalWPSource BC)
 (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))

theorem truncation_legacy (Y : ℝ) :
    truncation C.ambient BC WC g n hs X Y = DetectorProof.truncation C BC WC g n hs X Y := rfl

theorem actualTrace_legacy (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) :
    actualTrace C.ambient BC WC g n hs X b Q p L =
      DetectorProof.actualTrace C BC WC g n hs X b Q p L := rfl

theorem actualRemovedTrace_legacy (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) :
    actualRemovedTrace C.ambient BC WC g n hs X b Q p L =
      DetectorProof.actualRemovedTrace C BC WC g n hs X b Q p L := rfl

theorem retainedMass_legacy (S : SpectralGeometry H) (R : HuangSpectralRealization G H C S)
    (L : ℝ) (Q j : ℕ) :
    retainedMass C.ambient BC WC (AmbientSpectralRealization.ofLegacy R) g n hs X L Q j =
      CriticalMeanProof.retainedMass C BC WC S R g n hs X L Q j := rfl

theorem smoothRemovedTrace_legacy (S : SpectralGeometry H) (R : HuangSpectralRealization G H C S)
    (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ→ℝ) :
    smoothRemovedTrace C.ambient BC WC S (AmbientSpectralRealization.ofLegacy R) g n hs X b L Q ψ =
      CriticalMeanProof.smoothRemovedTrace C BC WC S R g n hs X b L Q ψ := rfl
end Legacy
end WP.V5.AmbientSpectral
