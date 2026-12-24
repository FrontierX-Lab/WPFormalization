import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPProbabilityFamily
import Papers.WP.Proof.Local.DisjointCarriers.ActualStableReferencePants

/-! For every stable type one actual labelled reference carries the fixed
physical Fenchel–Nielsen charts and finite WP orbifold measures throughout
its complete-cusped, positive and mixed boundary-length slices. -/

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

/-- The actual labelled moduli spaces of every stable type admit genuine
physical WP orbifold measures, finite and positive for every prescribed
nonnegative boundary length vector on one original reference. -/
theorem exists_actual_stable_WP_measure (g n : ℕ) (st : WP.Stable g n) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (D : ReferencePants R P g),
      ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        ∃ (F : BorderedWP.ClassicalFNCoordinates D L) (ν : Measure (BorderedWP.Moduli P L)),
          let M := actualGeometricMarkingGroup P
          Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
            (BorderedWP.actualBorderedInversePrecompositionAction P L M) ν) ∧
          0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  obtain ⟨R,P,D,_⟩ := exists_actual_reference_pants_with_cuff_lengths g n st
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact ⟨R,P,D,fun L hL => exists_actual_finite_fixed_WP_of_original_length_sections
    l D L hL (fun _ hK E ell => actual_reference_mixed_length_sections E hK ell)⟩

end WP.V5.GenuineChildCut
