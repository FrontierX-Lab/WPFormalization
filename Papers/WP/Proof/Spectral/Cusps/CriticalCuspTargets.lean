import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Spectral.Targets.CriticalTargets

/-! Statistical TARGET PROPOSITIONS ONLY. The source probability is the same
wpProbability G, whose actual WP symplectic-measure identification is missing.
No convergence, exclusion, or mean estimate is an assumption/structure field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Next
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking
open WP.V5.Task2.CriticalMoving.Joint
universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} (B : WP.V5.Local.Joint.SourceBundle A hc)

/-- Cusp count compatibility is backed by literal charts and core coverage. -/
structure CuspSequenceData (S : SourceSequence B) where
  atlas : ∀ i (X : S.Space i), Cusps.CuspAtlas ((S.family i).lift X).group
  count_eq : ∀ i (X : S.Space i), (atlas i X).count = S.cusps i

def residualSourceMeasure (S : SourceSequence B) (D : CuspSequenceData B S)
    (i : ℕ) (X : S.Space i) : Measure ActualOperator.LowEnergy :=
  Cusps.residualLowMeasure (D.atlas i X) ((S.family i).graph X)

def cuspidalSourceMeasure (S : SourceSequence B) (D : CuspSequenceData B S)
    (i : ℕ) (X : S.Space i) : Measure ActualOperator.LowEnergy :=
  Cusps.cuspidalLowMeasure (D.atlas i X) ((S.family i).graph X)

/-- Only normal counting and Borel properties of the two literal measures. -/
structure SplitCountingCertificates (S : SourceSequence B) (D : CuspSequenceData B S) : Prop where
  residual : ∀ i X, CountingCertificate _ (residualSourceMeasure B S D i X)
  cuspidal : ∀ i X, CountingCertificate _ (cuspidalSourceMeasure B S D i X)
  positiveMass : ∀ i, G.wpMeasure (S.genus i) (S.cusps i) (fun _ => 0) univ ≠ 0
  residualMeasurable : ∀ i, Measurable (fun X =>
    packageMeasure _ (residualSourceMeasure B S D i X) (residual i X))
  cuspidalMeasurable : ∀ i, Measurable (fun X =>
    packageMeasure _ (cuspidalSourceMeasure B S D i X) (cuspidal i X))

def residualSourcePoint (S : SourceSequence B) (D : CuspSequenceData B S)
    (C : SplitCountingCertificates B S D) (i : ℕ) (X : S.Space i) :=
  packageMeasure _ (residualSourceMeasure B S D i X) (C.residual i X)

def cuspidalSourcePoint (S : SourceSequence B) (D : CuspSequenceData B S)
    (C : SplitCountingCertificates B S D) (i : ℕ) (X : S.Space i) :=
  packageMeasure _ (cuspidalSourceMeasure B S D i X) (C.cuspidal i X)

def zeroLowPoint : WP.Probability.PointMeasure ActualOperator.LowEnergy :=
  ⟨0, inferInstance, inferInstance, fun _ _ _ => ⟨0, by simp⟩⟩

/-- Complete equation critical-residual-process: joint vague law and both
expected measures. No cusp/residual multiplicity or zero-mode is discarded. -/
def CriticalResidualCuspidalTarget (S : SourceSequence B) (D : CuspSequenceData B S)
    (C : SplitCountingCertificates B S D) (c : ℝ) (hE : ModelEnergyRange)
    (hν : IsFiniteMeasureOnCompacts (energyIntensity c hE)) : Prop :=
  letI := hν
  CriticalRegime S.genus S.cusps c → ActualNoncompactSequence B S →
    ∃ Q : ProbabilityMeasure (WP.Probability.PointMeasure ActualOperator.LowEnergy),
      WP.Probability.IsPoissonPointProcessLawAllFinite _ (energyIntensity c hE) Q ∧
      WP.Probability.LawConverges S.sourceMeasure
        (fun i X => (residualSourcePoint B S D C i X, cuspidalSourcePoint B S D C i X))
        Q (fun ξ => (ξ, zeroLowPoint)) ∧
      MeanVagueLimit _ S.sourceMeasure (residualSourcePoint B S D C) (energyIntensity c hE) ∧
      MeanVagueLimit _ S.sourceMeasure (cuspidalSourcePoint B S D C) 0

/-- Actual same-source lifted families at every stable type, for the uniform
statement. The original source probability is not supplied as a free field. -/
abbrev AllLiftedFamilies := ∀ g n (hs : WP.Stable g n), LiftedFamily (B.group g n hs)

structure AllCuspData (F : AllLiftedFamilies B) where
  atlas : ∀ g n hs (X : G.Moduli g n (fun _ => 0)),
    Cusps.CuspAtlas ((F g n hs).lift X).group
  count_eq : ∀ g n hs X, (atlas g n hs X).count = n

/-- Extended nonnegative count, retaining infinity rather than toReal junk. -/
def cuspWindowCount (F : AllLiftedFamilies B) (D : AllCuspData B F)
    (g n : ℕ) (hs : WP.Stable g n) (ε : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  Cusps.cuspidalLowMeasure (D.atlas g n hs X) ((F g n hs).graph X)
    {e | 0 < e.val ∧ e.val ≤ 1 / 4 - ε}

/-- Ordinary regularity of exactly that count; no mean bound is assumed. -/
def UniformCuspCountRegularity (F : AllLiftedFamilies B) (D : AllCuspData B F) : Prop :=
  (∀ g n (_hs : WP.Stable g n), G.wpMeasure g n (fun _ => 0) univ ≠ 0) ∧
  ∀ g n hs ε, 0 < ε → ε < 1 / 4 →
    Measurable (cuspWindowCount B F D g n hs ε) ∧
    ∀ X, cuspWindowCount B F D g n hs ε X < ⊤

/-- Complete uniform exclusion equation: n ranges from 1 to M*sqrt(g), including
subcritical n/sqrt(g)->0. Nonnegative expectations are actual lintegrals, so a
nonintegrable count cannot become zero. Empty finite-g envelopes have supremum 0. -/
def UniformCuspidalExclusionTarget (F : AllLiftedFamilies B) (D : AllCuspData B F)
    (_hreg : UniformCuspCountRegularity B F D) : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → ε < 1 / 4 →
    Tendsto (fun g : ℕ =>
      ⨆ n : {n : ℕ // 1 ≤ n ∧ (n : ℝ) ≤ M * Real.sqrt (g : ℝ) ∧ WP.Stable g n},
        ∫⁻ X, cuspWindowCount B F D g n.val n.property.2.2 ε X
          ∂wpProbability G g n.val) atTop (𝓝 0)

end WP.V5.Task2.CriticalMoving.Next
