import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Genuine finite sampled distance laws and the classical deterministic/random
reconstruction statements. No Brownian volume identification is assumed. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
namespace WP.V5.MeasuredGeometry

/-- Standard complete separable probability metric-measure data. The distinguished
root is independent data and may lie outside the probability support. -/
structure PolishPointedProbability extends PointedMeasured where
  complete : CompleteSpace toPointedMeasured
  secondCountable : SecondCountableTopology toPointedMeasured
  probability : IsProbabilityMeasure toPointedMeasured.measure

instance : CoeSort PolishPointedProbability Type := ⟨fun X => X.toPointedMeasured⟩
instance instMetricSpaceCarrier_3 (X : PolishPointedProbability) : MetricSpace X := X.metric
instance instMeasurableSpaceCarrier_3 (X : PolishPointedProbability) : MeasurableSpace X := X.measurable
instance instBorelSpaceCarrier_3 (X : PolishPointedProbability) : BorelSpace X := X.borel
instance instCompleteSpaceCarrier (X : PolishPointedProbability) : CompleteSpace X := X.complete
instance instSecondCountableTopologyCarrier (X : PolishPointedProbability) : SecondCountableTopology X := X.secondCountable
instance instIsProbabilityMeasureCarrierMeasure (X : PolishPointedProbability) : IsProbabilityMeasure X.measure := X.probability
instance instNonemptyCarrier_3 (X : PolishPointedProbability) : Nonempty X := ⟨X.root⟩

/-- Pointed probability classes retain exactly the support and the marked root. -/
def PointedProbabilityClass := Quot (fun X Y : PolishPointedProbability =>
  RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured)

def toPointedProbabilityClass (X : PolishPointedProbability) : PointedProbabilityClass :=
  Quot.mk _ X

def pointedProbabilityGPDistance (x y : PointedProbabilityClass) : ℝ :=
  sInf {δ : ℝ | ∃ X Y : PolishPointedProbability,
    toPointedProbabilityClass X = x ∧ toPointedProbabilityClass Y = y ∧
    δ = compactGP X.toPointedMeasured Y.toPointedMeasured}

instance : TopologicalSpace PointedProbabilityClass := distanceTopology pointedProbabilityGPDistance
instance : MeasurableSpace PointedProbabilityClass := borel PointedProbabilityClass
instance : BorelSpace PointedProbabilityClass := ⟨rfl⟩

/-- None indexes the separately marked root; some i indexes the ith iid sample. -/
abbrev SampledMatrix (k : ℕ) := (Option (Fin k) × Option (Fin k)) → ℝ

def finiteSampleMatrix (X : PolishPointedProbability) (k : ℕ) (x : Fin k → X) :
    SampledMatrix k :=
  fun p => dist (p.1.elim X.root x) (p.2.elim X.root x)

/-- The actual pushforward of k independent samples from the original measure. -/
def finiteSampleLaw (X : PolishPointedProbability) (k : ℕ) : Measure (SampledMatrix k) :=
  (Measure.pi (fun _ : Fin k => X.measure)).map (finiteSampleMatrix X k)

end WP.V5.MeasuredGeometry
