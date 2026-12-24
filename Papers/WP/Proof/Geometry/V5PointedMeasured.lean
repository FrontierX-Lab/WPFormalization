import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Actual bundled metric/measure data. All distances below are explicit infima
of the common-ambient costs; no distance is supplied as a new-result field. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
namespace WP.V5.MeasuredGeometry

/-- A genuine metric space, its Borel measure and a marked point. No support or
probability normalization is imposed on the marked point or measure. -/
structure PointedMeasured where
  Carrier : Type
  metric : MetricSpace Carrier
  measurable : MeasurableSpace Carrier
  borel : letI := metric; letI := measurable; BorelSpace Carrier
  root : Carrier
  measure : @Measure Carrier measurable

instance : CoeSort PointedMeasured Type := ⟨PointedMeasured.Carrier⟩
instance (X : PointedMeasured) : MetricSpace X := X.metric
instance (X : PointedMeasured) : MeasurableSpace X := X.measurable
instance (X : PointedMeasured) : BorelSpace X := X.borel

/-- The entire compact metric space is retained, including null geometry. -/
structure CompactPointedMeasured extends PointedMeasured where
  compact : CompactSpace toPointedMeasured
  finite : IsFiniteMeasure toPointedMeasured.measure

instance : CoeSort CompactPointedMeasured Type := ⟨fun X => X.toPointedMeasured⟩
instance (X : CompactPointedMeasured) : MetricSpace X := X.metric
instance (X : CompactPointedMeasured) : MeasurableSpace X := X.measurable
instance (X : CompactPointedMeasured) : BorelSpace X := X.borel
instance (X : CompactPointedMeasured) : CompactSpace X := X.compact
instance (X : CompactPointedMeasured) : IsFiniteMeasure X.measure := X.finite

/-- Properness and local finiteness are ordinary geometric/measure conditions,
not paper-specific convergence or coupling hypotheses. -/
structure ProperPointedMeasured extends PointedMeasured where
  proper : ProperSpace toPointedMeasured
  locallyFinite : IsLocallyFiniteMeasure toPointedMeasured.measure

instance : CoeSort ProperPointedMeasured Type := ⟨fun X => X.toPointedMeasured⟩
instance (X : ProperPointedMeasured) : MetricSpace X := X.metric
instance (X : ProperPointedMeasured) : MeasurableSpace X := X.measurable
instance (X : ProperPointedMeasured) : BorelSpace X := X.borel
instance (X : ProperPointedMeasured) : ProperSpace X := X.proper
instance (X : ProperPointedMeasured) : IsLocallyFiniteMeasure X.measure := X.locallyFinite

/-- Whole-space rooted measure-preserving isometry. -/
def RootedMeasuredIsometry (X Y : PointedMeasured) : Prop :=
  ∃ e : X ≃ᵢ Y, e X.root = Y.root ∧ X.measure.map e = Y.measure

/-- The root remains present even if it lies outside the measure support. -/
def rootedSupport (X : PointedMeasured) : Set X := X.measure.support ∪ {X.root}

/-- GP compares precisely the root-augmented supports, with the actual restricted
measures. Comap along a subtype inclusion is the measure on that subspace. -/
def RootedSupportIsometry (X Y : PointedMeasured) : Prop :=
  ∃ e : rootedSupport X ≃ᵢ rootedSupport Y,
    e ⟨X.root, Or.inr rfl⟩ = ⟨Y.root, Or.inr rfl⟩ ∧
    (X.measure.comap (Subtype.val : rootedSupport X → X)).map e =
      Y.measure.comap (Subtype.val : rootedSupport Y → Y)

/-- Canonical sum embeddings must preserve both actual source metrics. -/
def CompatibleSumMetric (X Y : PointedMeasured) (m : MetricSpace (X ⊕ Y)) : Prop :=
  letI := m
  Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y)

/-- ADH's sum convention, with a finite measure (not a probability) in the
Prokhorov term. The parameter m is quantified out in compactGHP. -/
def commonAmbientGHPCost (X Y : PointedMeasured) (m : MetricSpace (X ⊕ Y)) : ℝ :=
  letI := m
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  dist (Sum.inl X.root) (Sum.inr Y.root) +
    hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y)) +
    levyProkhorovDist (X.measure.map (Sum.inl : X → X ⊕ Y))
      (Y.measure.map (Sum.inr : Y → X ⊕ Y))

/-- The pointed GP cost omits exactly the Hausdorff term. -/
def commonAmbientGPCost (X Y : PointedMeasured) (m : MetricSpace (X ⊕ Y)) : ℝ :=
  letI := m
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  dist (Sum.inl X.root) (Sum.inr Y.root) +
    levyProkhorovDist (X.measure.map (Sum.inl : X → X ⊕ Y))
      (Y.measure.map (Sum.inr : Y → X ⊕ Y))

/-- Common-sum-metric formula. The GHP metric interpretation requires
compact finite-measure inputs. The GP formula also applies to complete separable
probability spaces. The general signature permits literal ambient balls. -/
def compactGHP (X Y : PointedMeasured) : ℝ :=
  sInf {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
    CompatibleSumMetric X Y m ∧ δ = commonAmbientGHPCost X Y m}

def compactGP (X Y : PointedMeasured) : ℝ :=
  sInf {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
    CompatibleSumMetric X Y m ∧ δ = commonAmbientGPCost X Y m}

/-- Closed balls carry the restricted ambient metric and the actual restricted
measure. In particular they are not given the intrinsic path metric. -/
def closedBallSpace (X : PointedMeasured) (r : ℝ≥0) : PointedMeasured where
  Carrier := Metric.closedBall X.root (r : ℝ)
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨X.root, by simp⟩
  measure := X.measure.comap (Subtype.val : Metric.closedBall X.root (r : ℝ) → X)

/-- Closed-ball measure normalization is exactly restriction, with no rescaling. -/
theorem closedBallSpace_measure (X : PointedMeasured) (r : ℝ≥0) :
    (closedBallSpace X r).measure.map (Subtype.val : Metric.closedBall X.root (r : ℝ) → X) =
      X.measure.restrict (Metric.closedBall X.root (r : ℝ)) := by
  exact map_comap_subtype_coe isClosed_closedBall.measurableSet X.measure

/-- Proper balls are genuine compact finite-measure spaces. -/
def ProperPointedMeasured.closedBall (X : ProperPointedMeasured) (r : ℝ≥0) :
    CompactPointedMeasured where
  toPointedMeasured := closedBallSpace X.toPointedMeasured r
  compact := by
    change CompactSpace (Metric.closedBall X.root (r : ℝ))
    infer_instance
  finite := by
    constructor
    change (X.measure.comap (Subtype.val : Metric.closedBall X.root (r : ℝ) → X)) univ < ∞
    rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet]
    rw [image_univ, Subtype.range_coe]
    exact (isCompact_closedBall X.root (r : ℝ)).measure_lt_top (μ := X.measure)

end WP.V5.MeasuredGeometry
