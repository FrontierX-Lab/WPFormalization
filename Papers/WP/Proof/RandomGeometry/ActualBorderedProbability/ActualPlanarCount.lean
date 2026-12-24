import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualMarkedPrimitiveClass
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.CountableMeasurableCard
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeLengthWindow
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! Closed length counts on the actual cofinite WP quotient are measurable.
A single reference index enumerates the original primitive classes, with
exact lengths and true labelled planar-side predicates on each fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.FN WP.V5.Local.BasedCarrier WP.V5.Local.MarkedReference WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.BorderedSource (continuous_representation_evaluation)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [IsCancelSMul l.group ℍ]

private theorem actual_axial_closed_window (L : ℝ) :
    MeasurableSet {a : PSL2 | IsAxial a ∧ pslWaistLength a ≤ L} := by
  have hAx := (isOpen_axial_waist_length_window univ isOpen_univ).measurableSet
  have hHi := (isOpen_axial_waist_length_window (Ioi L) isOpen_Ioi).measurableSet
  convert hAx.diff hHi using 1
  ext a
  simp only [mem_ofPred_eq,mem_sdiff,mem_univ,and_true,mem_Ioi]
  exact ⟨fun h => ⟨h.1,fun hh => not_lt_of_ge h.2 hh.2⟩,
    fun h => ⟨h.1,le_of_not_gt (fun hh => h.2 ⟨h.1,hh⟩)⟩⟩

/-- Any fixed selection of primitive reference indices has a measurable
count under a closed actual physical length bound. -/
theorem measurable_actual_marked_primitive_prefix (p : Classes.Primitive l.group → Prop)
    (L : ℝ) : Measurable (fun ρ : FN.MarkedRepresentation P =>
      Nat.card {c : Classes.Primitive l.group //
        pslWaistLength (ρ.val.hom (nativeReferencePSLAxis R.val l c).deck) ≤ L ∧ p c}) := by
  let A := Classes.Primitive l.group
  let : Countable (ReferenceWordClass R.val) := Quotient.mk_surjective.countable
  let : Countable A := (native_reference_word_injective R.val l).countable
  apply measurable_card_of_countable_sections
  intro c
  let a := nativeReferencePSLAxis R.val l c
  have hEval : Measurable (fun ρ : FN.MarkedRepresentation P => ρ.val.hom a.deck) :=
    (continuous_representation_evaluation R a.deck).measurable.comp measurable_subtype_coe
  have hAx (ρ : FN.MarkedRepresentation P) : IsAxial (ρ.val.hom a.deck) :=
    (actual_marked_image_axial_iff ρ a.deck).mpr
      ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  by_cases hc : p c
  · have hSet : {ρ : FN.MarkedRepresentation P |
        pslWaistLength (ρ.val.hom a.deck) ≤ L ∧ p c} =
      (fun ρ : FN.MarkedRepresentation P => ρ.val.hom a.deck) ⁻¹'
        {d : PSL2 | IsAxial d ∧ pslWaistLength d ≤ L} := by
      ext ρ
      simp only [mem_ofPred_eq,mem_preimage,hAx ρ,hc,and_true,true_and]
    change MeasurableSet {ρ : FN.MarkedRepresentation P |
      pslWaistLength (ρ.val.hom a.deck) ≤ L ∧ p c}
    rw [hSet]
    exact hEval (actual_axial_closed_window L)
  · simp only [hc,and_false,Set.ofPred_false]
    exact MeasurableSet.empty

end WP.V5.GenuineChildCut
