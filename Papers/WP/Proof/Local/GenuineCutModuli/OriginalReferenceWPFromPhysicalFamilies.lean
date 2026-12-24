import Papers.WP.Proof.Local.GenuineCutModuli.OriginalConnectedReferenceWPOrbifold
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistRetentionFromFamily

/-! Genuine local length and twist families supply the physical charts
used by the original WP quotient, with the actual trinion stock fixed once. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

include l in
/-- Local original holonomy families give the actual fixed physical FN
chart. The compact trinion comparison is supplied by the literal ideal reference. -/
theorem exists_actual_original_reference_FN_chart_of_local_holonomy_families
    (D : ReferencePants R P g) {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hFamilies : ∀ ell : PositiveInternalCuffLengths g n,
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ family : U → (Fin (pantsDimension g n) → ℝ) → BorderedWP.MarkedRepresentation P L,
          Continuous (fun z => BorderedWP.toMarkedClass (family z 0)) ∧
          (∀ z i, physicalLength ((family z 0).val.hom (D.axis i).deck) = z.val.val i) ∧
          ∀ z p i t, ∃ τ : BorderedWP.MarkedRepresentation P L,
            BorderedWP.PhysicalTwistRelation D i (family z p) τ t ∧
            BorderedWP.toMarkedClass τ =
              BorderedWP.toMarkedClass (family z (Function.update p i (p i+t)))) :
    Nonempty (BorderedWP.ClassicalFNCoordinates D L) := by
  obtain ⟨R₃,P₃,⟨D₃⟩⟩ := exists_actual_ideal_trinion_reference_pants
  exact exists_actual_fixed_FN_coordinates_of_length_twist_families l D R₃ P₃ D₃ hL hFamilies

end WP.V5.GenuineChildCut
