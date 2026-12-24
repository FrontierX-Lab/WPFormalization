import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.PointMeasureCountReconstruction
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.Topology.Metrizable.Urysohn

/-! Restriction of actual point measures to arbitrary Borel sets, and the
corresponding restriction of genuine Poisson laws. -/
noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped _root_.Topology ENNReal CompactlySupported

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

def pointMeasureRestrict (A : Set E) (hA : MeasurableSet A) (ξ : PointMeasure E) : PointMeasure E where
  toMeasure := ξ.toMeasure.restrict A
  locallyFinite := inferInstance
  regular := inferInstance
  integerOnRelCompact := by
    intro B hB hc
    rw [Measure.restrict_apply hB]
    exact ξ.integerOnRelCompact _ (hB.inter hA)
      (hc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))

def relCompactWindowInter (A : Set E) (hA : MeasurableSet A)
    (B : RelCompactBorelWindow E) : RelCompactBorelWindow E :=
  ⟨B.carrier ∩ A, B.measurableSet.inter hA,
    B.compactClosure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)⟩

theorem pointMeasureRestrict_count (A : Set E) (hA : MeasurableSet A)
    (ξ : PointMeasure E) (B : RelCompactBorelWindow E) :
    (pointMeasureRestrict A hA ξ).count E B = ξ.count E (relCompactWindowInter A hA B) := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec, ← PointMeasure.count_spec]
  exact Measure.restrict_apply B.measurableSet

theorem measurable_pointMeasureRestrict (A : Set E) (hA : MeasurableSet A) :
    Measurable (pointMeasureRestrict A hA) := by
  let : SecondCountableTopology (PointMeasure E) :=
    (pointMeasure_vague_metrizable_secondCountable E).2
  apply CountReconstruction.pointMeasure_measurable_of_integrals
  intro f
  have he (ξ : PointMeasure E) :
      (∫ x, f x ∂(pointMeasureRestrict A hA ξ).toMeasure) =
      ∫ x, A.indicator f x ∂ξ.toMeasure :=
    (integral_indicator hA).symm
  simp only [he]
  exact pointMeasure_integral_measurable
    ((show Measurable (fun x => f x) from f.continuous.measurable).indicator hA)

def pointMeasureRestrictionLaw (A : Set E) (hA : MeasurableSet A)
    (Q : ProbabilityMeasure (PointMeasure E)) : ProbabilityMeasure (PointMeasure E) :=
  Q.map (pointMeasureRestrict A hA)

/-- Restricting the actual random counting measure restricts the intensity,
for every Borel set (including unbounded sets). -/
theorem pointMeasureRestrictionLaw_isPoisson
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (A : Set E) (hA : MeasurableSet A) :
    IsPoissonPointProcessLaw E (ν.restrict A) (pointMeasureRestrictionLaw A hA Q) := by
  intro d B hd
  let C : Fin d → RelCompactBorelWindow E := fun i => relCompactWindowInter A hA (B i)
  have hC : DisjointWindows E C := fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left
  have h := hQ d C hC
  have hr : windowRates E ν C = windowRates E (ν.restrict A) B := by
    funext i
    change (ν ((B i).carrier ∩ A)).toNNReal = ((ν.restrict A) (B i).carrier).toNNReal
    rw [Measure.restrict_apply (B i).measurableSet]
  have he : windowCountVector E B ∘ pointMeasureRestrict A hA = windowCountVector E C := by
    funext ξ i
    exact pointMeasureRestrict_count A hA ξ (B i)
  have hm : Measurable (windowCountVector E B) :=
    Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (B i))
  refine ⟨hm.aemeasurable, ?_⟩
  change ((Q : Measure (PointMeasure E)).map (pointMeasureRestrict A hA)).map (windowCountVector E B) = _
  rw [Measure.map_map hm (measurable_pointMeasureRestrict A hA), he, h.map_eq, hr]

end WP.Probability
