import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheeger
import Papers.WP.Proof.Spectral.Targets.SupercriticalTargets

/-! Further TARGET PROPOSITIONS ONLY, without inhabitants. The statistical
claim still lacks actual WP measure identification. Its Cheeger observable is
fixed by the same quotient metric and area as the actual closed PDE operator;
it is never supplied by an arbitrary function or a ratio-law field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Next
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking
open WP.V5.Task2.CriticalMoving.Joint
universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : WP.V5.Local.Joint.CompleteAmbient A}
  (B : WP.V5.Local.Joint.SourceBundle A hc)

/-- Same X, same SL lift, same native quotient metric, same actual area. -/
def sourceCheegerENN (S : SourceSequence B) (i : ℕ) (X : S.Space i) : ℝ≥0∞ :=
  Cheeger.actualBVCheeger ((S.family i).lift X).group

/-- An ordinary finite-value property of the fixed isoperimetric observable.
No convergence or comparison to a spectral statistic occurs here. -/
def SourceCheegerFinite (S : SourceSequence B) : Prop :=
  ∀ i (X : S.Space i), sourceCheegerENN B S i X < ⊤

/-- Real Cheeger value is defined only under a finite-value certificate. -/
def sourceCheeger (S : SourceSequence B) (hf : SourceCheegerFinite B S)
    (i : ℕ) (X : S.Space i) : ℝ :=
  WP.Analysis.RelaxedCheeger.finiteCheeger
    (ActualPDE.surfaceArea ((S.family i).lift X).group) (hf i X)

/-- Ordinary measurability and positivity specifications, not inhabitants.
These concern only the already defined observable, never a limiting law. -/
def CheegerObservableSpecification (S : SourceSequence B)
    (hf : SourceCheegerFinite B S) : Prop :=
  (∀ i, Measurable (sourceCheeger B S hf i)) ∧
  ∀ i (X : S.Space i), 0 < sourceCheegerENN B S i X

/-- Independent smooth/BV identification obligation on every actual quotient.
Completeness is supplied explicitly and never inferred from n. This statement
has no inhabitant, and asserts no spectral comparison or WP statistic. -/
def SourceSmoothBVIdentificationTarget (S : SourceSequence B) : Prop :=
  ∀ i (X : S.Space i),
    CompleteSpace (ActualPDE.Surface ((S.family i).lift X).group) ∧
    Cheeger.SmoothBVIdentificationTarget ((S.family i).lift X).group

/-- Complete equation super-gap as a statistical target: first-gap survival and
convergence in probability of G/h_BV to 1/pi. Reading h_BV as the paper's smooth
h additionally needs SourceSmoothBVIdentificationTarget and its presentation
compatibility. No theorem stub or target-validity field is introduced. -/
def SupercriticalFullGapTarget (S : SourceSequence B)
    (C : ScaledProcessCertificates B S) (hf : SourceCheegerFinite B S) : Prop :=
  SupercriticalGapSurvivalTarget B S C ∧
  (SupercriticalRegime S.genus S.cusps → ActualNoncompactSequence B S →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => S.sourceMeasure i
        {X | ε < |S.gap i X / sourceCheeger B S hf i X - 1 / Real.pi|})
        atTop (𝓝 0))

end WP.V5.Task2.CriticalMoving.Next
