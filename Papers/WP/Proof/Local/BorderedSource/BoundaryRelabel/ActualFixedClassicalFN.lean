import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinePantsChamberRigidity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointBorderedSlices
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualDisjointRetwistLength
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedFNFromRawTwists

/-! On a genuine fixed mixed-end slice the only remaining chart datum is
a continuous original holonomy realization of each internal length vector. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.V5.Stage1.CoherentLift

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ}
  (W₀ : ClassicalWPSource B) (st : WP.Stable g n)

local notation "S" => W₀.typeData g n st
local notation "P" => (S).referencePeripheral
local notation "R" => (S).reference
local notation "E" => (S).pants
local notation "I" => Fin (pantsDimension g n)

/-- Local continuous realizations of the original cuff lengths supply the
actual full classical FN chart. The actual chamber comparison gives exact
transitivity, and the physical transverse lengths give the twist origins. -/
theorem exists_actual_classical_mixed_FN_coordinates_of_local_length_sections
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hPhysical : ∀ ell : PositiveInternalCuffLengths g n,
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → BorderedWP.MarkedClass P L, Continuous s ∧
          ∀ z : U, ∀ (ρ : BorderedWP.MarkedRepresentation P L),
            BorderedWP.toMarkedClass ρ = s z →
              ∀ i : I, physicalLength (ρ.val.hom ((E).axis i).deck) = z.val.val i) :
    Nonempty (BorderedWP.ClassicalFNCoordinates E L) := by
  let l := classicalLift (Deck (R).val) (R).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck (R).val) (R).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R).val) (R).val.property.2
  let T := W₀.typeData 0 3 (by decide)
  exact exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections l E T.reference
    T.referencePeripheral T.pants L hL
    (original_mixed_slice_retains_raw_physical_twist_native W₀ st E) hPhysical

end WP.V5.Local.BorderedSource
