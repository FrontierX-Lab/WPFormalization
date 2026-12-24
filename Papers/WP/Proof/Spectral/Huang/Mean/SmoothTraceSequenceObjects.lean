import Papers.WP.Proof.Spectral.Huang.Mean.ExpectedTraceBridges
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedCorrectionTransport
import Papers.WP.Proof.Spectral.Huang.Mean.EventualProbability
import Papers.WP.Proof.Spectral.Huang.Mean.SequenceTraceLossRates

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource MeasureTheory

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

/-- A total sequence adapter, equal to the literal smooth trace on every
stable surface. The explicit zero default only concerns inadmissible types;
all arguments later use g≥3 eventually. No all-index noncompactness is added. -/
def totalSmoothTrace (g n : ℕ) (X : G.Moduli g n (fun _=>0))
    (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  if hs : WP.Stable g n then smoothRemovedTrace A B W S R g n hs X b L Q ψ else 0

lemma totalSmoothTrace_of_stable (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ → ℝ) :
    totalSmoothTrace A B W S R g n X b L Q ψ = smoothRemovedTrace A B W S R g n hs X b L Q ψ := by
  simp only [totalSmoothTrace,dite_eq_left hs]

def expectedSmoothTrace (g n : ℕ) (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ X,totalSmoothTrace A B W S R g n X b L Q ψ ∂wpProbability G g n

lemma expectedSmoothTrace_of_stable (g n : ℕ) (hs : WP.Stable g n)
    (b : HuangBump) (L : ℝ) (Q : ℕ) (ψ : ℝ → ℝ) :
    expectedSmoothTrace A B W S R g n b L Q ψ =
      ∫ X,smoothRemovedTrace A B W S R g n hs X b L Q ψ ∂wpProbability G g n := by
  simp only [expectedSmoothTrace,totalSmoothTrace_of_stable A B W S R g n hs]

end WP.V5.Spectral.CriticalMeanProof
