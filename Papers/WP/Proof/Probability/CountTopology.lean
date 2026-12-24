import Papers.WP.Proof.Probability.CountVagueDeterministic
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# A count-topology wrapper for genuine point measures

The wrapper retains the actual point-measure carrier. Its auxiliary topology
is induced by the selected natural-valued window counts. The identity to the
original compact-test vague space is continuous; for a countable continuity
window basis the two Borel spaces are measurably equivalent.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Set
open scoped _root_.Topology

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]

/-- The actual point-measure carrier, carrying the auxiliary count topology. -/
def PointMeasureCountSpace (_R : Set (RelCompactBorelWindow E)) := PointMeasure E

/-- Identity from the auxiliary wrapper to the original vague point measures. -/
def countSpaceToVague (R : Set (RelCompactBorelWindow E)) :
    PointMeasureCountSpace E R → PointMeasure E := fun ξ => ξ

/-- Identity from the original vague point measures to the auxiliary wrapper. -/
def countSpaceOfVague (R : Set (RelCompactBorelWindow E)) :
    PointMeasure E → PointMeasureCountSpace E R := fun ξ => ξ

/-- The selected genuine natural-valued count coordinates. -/
def countSpaceCoordinates (R : Set (RelCompactBorelWindow E))
    (ξ : PointMeasureCountSpace E R) : R → ℕ :=
  fun B => (countSpaceToVague E R ξ).count E B

instance (R : Set (RelCompactBorelWindow E)) :
    TopologicalSpace (PointMeasureCountSpace E R) :=
  TopologicalSpace.induced (countSpaceCoordinates E R) inferInstance

instance (R : Set (RelCompactBorelWindow E)) :
    MeasurableSpace (PointMeasureCountSpace E R) := borel (PointMeasureCountSpace E R)

instance (R : Set (RelCompactBorelWindow E)) :
    BorelSpace (PointMeasureCountSpace E R) := ⟨rfl⟩

@[simp] theorem countSpaceToVague_ofVague (R : Set (RelCompactBorelWindow E))
    (ξ : PointMeasure E) : countSpaceToVague E R (countSpaceOfVague E R ξ) = ξ := rfl

@[simp] theorem countSpaceOfVague_toVague (R : Set (RelCompactBorelWindow E))
    (ξ : PointMeasureCountSpace E R) : countSpaceOfVague E R (countSpaceToVague E R ξ) = ξ := rfl

@[simp] theorem countSpaceCoordinates_ofVague (R : Set (RelCompactBorelWindow E))
    (ξ : PointMeasure E) (B : R) :
    countSpaceCoordinates E R (countSpaceOfVague E R ξ) B = ξ.count E B := rfl

theorem countSpaceCoordinates_isInducing (R : Set (RelCompactBorelWindow E)) :
    _root_.Topology.IsInducing (countSpaceCoordinates E R) := ⟨rfl⟩

theorem continuous_countSpaceCoordinates (R : Set (RelCompactBorelWindow E)) :
    Continuous (countSpaceCoordinates E R) := continuous_induced_dom

instance (R : Set (RelCompactBorelWindow E)) [Countable R] :
    SecondCountableTopology (PointMeasureCountSpace E R) :=
  (countSpaceCoordinates_isInducing E R).secondCountableTopology

theorem continuous_countSpaceCount (R : Set (RelCompactBorelWindow E)) (B : R) :
    Continuous (fun ξ : PointMeasureCountSpace E R => (countSpaceToVague E R ξ).count E B) :=
  (continuous_apply B).comp (continuous_countSpaceCoordinates E R)

variable [BorelSpace E] [SecondCountableTopology E]

/-- The auxiliary count topology is finer than the actual compact-test vague topology. -/
theorem continuous_countSpaceToVague
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) : Continuous (countSpaceToVague E R) := by
  let : Countable R := hR.countable.to_subtype
  apply pointMeasure_continuous_of_basis_counts hR
  intro B hB
  exact continuous_countSpaceCount E R ⟨B, hB⟩

theorem measurable_countSpaceToVague
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) : Measurable (countSpaceToVague E R) :=
  (continuous_countSpaceToVague E hR).measurable

variable [T2Space E] [LocallyCompactSpace E]

/-- All auxiliary Borel sets are actual vague-Borel sets, because genuine
window counts are measurable and the count-coordinate product is countable. -/
theorem measurable_countSpaceOfVague (R : Set (RelCompactBorelWindow E)) [Countable R] :
    Measurable (countSpaceOfVague E R) := by
  have hm : Measurable (fun ξ : PointMeasure E => fun B : R => ξ.count E B) :=
    Measurable.of_eval (fun B => pointMeasure_vague_count_measurable B.val)
  change @Measurable _ _ _ (borel (PointMeasureCountSpace E R)) (countSpaceOfVague E R)
  rw [borel_comap, measurable_comap_iff]
  rw [← BorelSpace.measurable_eq (α := R → ℕ)]
  exact hm

/-- The same actual point measures have the same Borel sets under the count
topology and the genuine vague topology. -/
def measurableEquivCountSpaceVague
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) :
    PointMeasureCountSpace E R ≃ᵐ PointMeasure E := by
  letI : Countable R := hR.countable.to_subtype
  exact
    { toFun := countSpaceToVague E R
      invFun := countSpaceOfVague E R
      left_inv := countSpaceOfVague_toVague E R
      right_inv := countSpaceToVague_ofVague E R
      measurable_toFun := measurable_countSpaceToVague E hR
      measurable_invFun := measurable_countSpaceOfVague E R }

end WP.Probability
