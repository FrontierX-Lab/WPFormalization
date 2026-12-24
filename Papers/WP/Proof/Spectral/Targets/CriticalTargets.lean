import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity

/-! STATISTICAL TARGET PROPOSITIONS ONLY. There is no theorem or inhabitant.
The current abstract G.wpMeasure is not identified with the actual symplectic
WP measure on this geometric family, so SourceBundle alone cannot imply these
claims. A reweighting with the same total mass is not excluded by its fields.
These definitions must not be native-associated as proved paper theorems. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Next
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology CompactlySupported
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking
open WP.V5.Task2.CriticalMoving.Joint
universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : WP.V5.Local.Joint.CompleteAmbient A}
  (B : WP.V5.Local.Joint.SourceBundle A hc)

/-- Ordinary geometric data along stable types. The probability source is not
a field: it is always the original wpProbability G at those same types. -/
structure SourceSequence where
  genus : ℕ → ℕ
  cusps : ℕ → ℕ
  stable : ∀ i, WP.Stable (genus i) (cusps i)
  family : ∀ i, LiftedFamily (B.group (genus i) (cusps i) (stable i))

namespace SourceSequence
variable {B} (S : SourceSequence B)

abbrev Space (i : ℕ) := G.Moduli (S.genus i) (S.cusps i) (fun _ => 0)

def sourceMeasure (i : ℕ) : Measure (S.Space i) :=
  wpProbability G (S.genus i) (S.cusps i)

def gap (i : ℕ) (X : S.Space i) : ℝ := actualGapVariable (S.family i) X

end SourceSequence

/-- These are ordinary properties of the literal operator counting measures.
No spectral statistic, mean estimate or convergence is assumed. -/
structure ProcessCertificates (S : SourceSequence B) : Prop where
  counting : ∀ i, LowCountingCertificate (S.family i)
  measurable : ∀ i, Measurable (actualLowPoint (S.family i) (counting i))
  gap_measurable : ∀ i, Measurable (S.gap i)
  positiveMass : ∀ i, G.wpMeasure (S.genus i) (S.cusps i) (fun _ => 0) univ ≠ 0

def sourcePoint (S : SourceSequence B) (C : ProcessCertificates B S)
    (i : ℕ) (X : S.Space i) : WP.Probability.PointMeasure ActualOperator.LowEnergy :=
  actualLowPoint (S.family i) (C.counting i) X

/-- Eventual actual noncompactness, never inferred from a numeric cusp label.
Finite prefixes may include closed surfaces; all limiting claims ignore them. -/
def ActualNoncompactSequence (S : SourceSequence B) : Prop :=
  ∀ᶠ i : ℕ in atTop, ∀ X : S.Space i,
    ¬ IsCompact (univ : Set (ActualPDE.Surface ((S.family i).lift X).group))

def CriticalRegime (g n : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto g atTop atTop ∧ 0 < c ∧
    Tendsto (fun i => (n i : ℝ) / Real.sqrt (g i : ℝ)) atTop (𝓝 c)

/-- Capped first energy of an actual point measure. Its definition also permits
a zero atom; absence of such an atom in the PPP is a separate target conclusion. -/
def firstGap (ξ : WP.Probability.PointMeasure ActualOperator.LowEnergy) : ℝ :=
  sInf ({(1 / 4 : ℝ)} ∪
    {x : ℝ | ∃ e : ActualOperator.LowEnergy, x = e.val ∧ 0 < ξ.toMeasure {e}})

/-- The full PPP/mean/gap part of the critical theorem. The residual/cuspidal
joint assertion and its uniform exclusion have separate target propositions
in Spectral.Cusps.CriticalCuspTargets and are not omitted from the parent.
This is only a target proposition, never an assumption or an asserted theorem. -/
def CriticalPPPGapMeanTarget (S : SourceSequence B) (C : ProcessCertificates B S)
    (c : ℝ) (hE : ModelEnergyRange)
    (hν : IsFiniteMeasureOnCompacts (energyIntensity c hE)) : Prop :=
  letI := hν
  CriticalRegime S.genus S.cusps c → ActualNoncompactSequence B S →
    ∃ Q : ProbabilityMeasure (WP.Probability.PointMeasure ActualOperator.LowEnergy),
      WP.Probability.IsPoissonPointProcessLawAllFinite _ (energyIntensity c hE) Q ∧
      WP.Probability.LawConverges S.sourceMeasure (sourcePoint B S C) Q id ∧
      MeanVagueLimit _ S.sourceMeasure (sourcePoint B S C) (energyIntensity c hE) ∧
      Measurable firstGap ∧
      WP.Probability.LawConverges S.sourceMeasure S.gap Q firstGap ∧
      (Q : Measure _) {ξ | 0 < firstGap ξ ∧ firstGap ξ < 1 / 4} = 1 ∧
      (∀ t : ℝ, 0 ≤ t → t < 1 / 4 →
        (Q : Measure _) {ξ | t < firstGap ξ} =
          ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
            {e : ActualOperator.LowEnergy | e.val ≤ t}).toReal)))

/-- Continuity-window mean statement for the same full actual spectral measure.
This is a component target of the critical mean-measure assertion. -/
def CriticalFiniteWindowMeanTarget (S : SourceSequence B) (C : ProcessCertificates B S)
    (c : ℝ) (hE : ModelEnergyRange) : Prop :=
  CriticalRegime S.genus S.cusps c → ActualNoncompactSequence B S →
    FiniteWindowMeanLimit _ S.sourceMeasure (sourcePoint B S C) (energyIntensity c hE)

end WP.V5.Task2.CriticalMoving.Next
