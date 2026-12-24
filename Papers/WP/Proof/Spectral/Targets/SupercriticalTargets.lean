import Papers.WP.Proof.Spectral.Targets.CriticalTargets

/-! More STATISTICAL TARGET PROPOSITIONS, without inhabitants or theorem stubs.
They use the fixed actual low measure and the source's explicit A_g. The full
supercritical theorem's same-source Cheeger ratio is separately represented
in Spectral.Cheeger.CheegerTargets. -/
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

def SupercriticalRegime (g n : ℕ → ℕ) : Prop :=
  Tendsto g atTop atTop ∧
    Tendsto (fun i => (n i : ℝ) / Real.sqrt (g i : ℝ)) atTop atTop ∧
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop, (n i : ℝ) ≤ M * (g i : ℝ)

/-- Ordinary counting and measurability certificates, ONLY for the specified
pushforward by A_g*lambda of the specified actual operator counting measure. -/
structure ScaledProcessCertificates (S : SourceSequence B) : Prop where
  counting : ∀ i, ScaledCountingCertificate (S.family i) P (S.genus i) (S.cusps i)
  measurable : ∀ i, Measurable
    (actualScaledPoint (S.family i) P (S.genus i) (S.cusps i) (counting i))
  gap_measurable : ∀ i, Measurable (S.gap i)
  positiveMass : ∀ i, G.wpMeasure (S.genus i) (S.cusps i) (fun _ => 0) univ ≠ 0

def sourceScaledPoint (S : SourceSequence B) (C : ScaledProcessCertificates B S)
    (i : ℕ) (X : S.Space i) : WP.Probability.PointMeasure ℝ≥0 :=
  actualScaledPoint (S.family i) P (S.genus i) (S.cusps i) (C.counting i) X

/-- Complete equation super-PPP as a target, with true vague topology and all
positive subquarter eigenvalue multiplicities. No first-moment assertion is added. -/
def SupercriticalPPPTarget (S : SourceSequence B) (C : ScaledProcessCertificates B S)
    (hν : IsFiniteMeasureOnCompacts supercriticalIntensity) : Prop :=
  letI := hν
  SupercriticalRegime S.genus S.cusps → ActualNoncompactSequence B S →
    ∃ Q : ProbabilityMeasure (WP.Probability.PointMeasure ℝ≥0),
      WP.Probability.IsPoissonPointProcessLawAllFinite _ supercriticalIntensity Q ∧
      WP.Probability.LawConverges S.sourceMeasure (sourceScaledPoint B S C) Q id

/-- The first-point survival component of super-gap. The separate Cheeger-ratio
target uses the literal BV observable and retains its smooth identification. -/
def SupercriticalGapSurvivalTarget (S : SourceSequence B)
    (_C : ScaledProcessCertificates B S) : Prop :=
  SupercriticalRegime S.genus S.cusps → ActualNoncompactSequence B S →
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => S.sourceMeasure i
        {X | t < WP.V5.DenseGeometry.supercriticalScale P (S.genus i) (S.cusps i) * S.gap i X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-(t ^ 2)))))

end WP.V5.Task2.CriticalMoving.Next
