import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinePantsChamberRigidity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedWaistAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalPhysicalTwistCoordinateAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedFNFromRawTwists

/-! The genuine graph family at each length already supplies literal
physical twists at every original mixed representation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ}

/-- If the given physical length family realizes all exact one-cuff
changes of its real parameters, every raw physical twist stays in the
original mixed slice. This uses actual marked fine-chamber rigidity. -/
theorem actual_mixed_physical_twists_retained_of_length_families
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (R₃ : CofiniteSurfaceGroup) (P₃ : PeripheralSystem R₃.val 3)
    (D₃ : ReferencePants R₃ P₃ 0)
    (hFamily : ∀ ell : PositiveInternalCuffLengths g n,
      ∃ family : (Fin (pantsDimension g n) → ℝ) → BorderedWP.MarkedRepresentation P L,
        (∀ i, physicalLength ((family 0).val.hom (D.axis i).deck) = ell.val i) ∧
        ∀ p i t, ∃ τ : BorderedWP.MarkedRepresentation P L,
          BorderedWP.PhysicalTwistRelation D i (family p) τ t ∧
          BorderedWP.toMarkedClass τ =
            BorderedWP.toMarkedClass (family (Function.update p i (p i+t)))) :
    ∀ i, RetainsMixedSliceUnderPhysicalTwist (L := L) D i := by
  intro i ρ ω t hRaw
  let ell : PositiveInternalCuffLengths g n :=
    ⟨fun j => physicalLength (ρ.val.hom (D.axis j).deck),fun j => by
      let a : AxialPSL := ⟨ρ.val.hom (D.axis j).deck,marked_reference_axis_is_axial ρ l (D.axis j)⟩
      exact (exists_actualAxialPhysicalTranslation_frame a).choose_spec.1⟩
  obtain ⟨family,hLength,hStep⟩ := hFamily ell
  have hRigidity := actual_reference_fine_chambers_have_unique_conjugator D l R₃ P₃ D₃
    (family 0) ρ hLength
  obtain ⟨p,hP⟩ :=
    original_fine_physical_twist_family_exhausts_length_fibre D l family ρ hStep hRigidity
  obtain ⟨τ,hTw,_⟩ := hStep p i t
  obtain ⟨c,hc⟩ := actual_mixed_marked_conjugate_of_class_eq (family p) ρ hP
  obtain ⟨η,_,hEta⟩ := original_bordered_postconjugated_representative τ c⁻¹
  have hRel := original_physicalTwistRelation_postconjugate D i (family p) τ ρ η c⁻¹ t
    (fun d => by rw [inv_inv,hc d]) hEta hTw
  have he := original_bordered_raw_physical_twist_unique i ρ.val ω η.val t hRaw hRel
  exact he.symm ▸ η.property


/-- Local genuine length families with full real physical twist parameters
construct the original fixed FN chart at the given external lengths. -/
theorem exists_actual_fixed_FN_coordinates_of_length_twist_families
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (R₃ : CofiniteSurfaceGroup) (P₃ : PeripheralSystem R₃.val 3)
    (D₃ : ReferencePants R₃ P₃ 0) (hL : ∀ i, 0 ≤ L i)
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
  apply exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections l D R₃ P₃ D₃ L hL
  · apply actual_mixed_physical_twists_retained_of_length_families l D R₃ P₃ D₃
    intro ell
    obtain ⟨U,_,hEll,family,_,hLen,hTwist⟩ := hFamilies ell
    let q : U := ⟨ell,hEll⟩
    exact ⟨family q,hLen q,hTwist q⟩
  · intro ell
    obtain ⟨U,hU,hEll,family,hCont,hLen,_⟩ := hFamilies ell
    refine ⟨U,hU,hEll,fun z => BorderedWP.toMarkedClass (family z 0),hCont,fun z ρ hρ i => ?_⟩
    obtain ⟨c,hc⟩ := actual_mixed_marked_conjugate_of_class_eq (family z 0) ρ hρ.symm
    rw [hc]
    have he := physicalLength_conjugate ((family z 0).val.hom (D.axis i).deck) c⁻¹
    refine Eq.trans ?_ (hLen z i)
    simpa only [inv_inv] using he

end WP.V5.Local.BorderedSource
