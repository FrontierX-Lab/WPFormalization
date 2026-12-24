import Papers.WP.Proof.Local.GenuineCutModuli.ActualStableWPMeasure
import Papers.WP.Proof.Local.WeilPetersson.ActualPositiveReferencePeripherals

/-! One positive ordered reference peripheral system supplies the actual
physical WP measure at every admissible boundary length of a stable type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers

/-- The stable original WP family can choose its original reference with
each indexed primitive peripheral positively oriented on the same
represented cusp, while retaining all nonnegative physical boundary slices. -/
theorem exists_actual_stable_WP_measure_of_positive_labels (g n : ℕ) (st : WP.Stable g n) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (D : ReferencePants R P g),
      (∀ j, PositiveParabolicPSL (P.generator j : PSL2)) ∧
      ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        ∃ (F : BorderedWP.ClassicalFNCoordinates D L) (ν : Measure (BorderedWP.Moduli P L)),
          let M := actualGeometricMarkingGroup P
          Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
            (BorderedWP.actualBorderedInversePrecompositionAction P L M) ν) ∧
          0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  obtain ⟨R,Q,E,_⟩ := exists_actual_reference_pants_with_cuff_lengths g n st
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  obtain ⟨P,D,_,hPositive⟩ := exists_actual_positive_labelled_reference_pants E
  let l := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact ⟨R,P,D,hPositive,fun L hL => exists_actual_finite_fixed_WP_of_original_length_sections
    l D L hL (fun _ hK E ell => actual_reference_mixed_length_sections E hK ell)⟩

end WP.V5.GenuineChildCut
