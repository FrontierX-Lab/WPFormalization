import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledOrbitMembership
import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementIntrinsicCount

/-! Exact simplex count for a single prescribed cut type on the actual marked complement. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements
open WP.V5.DenseGeometry.LengthSimplex

variable
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Source : SourceBundle A hc}
    {g n r : ℕ} {hStable : WP.Stable g n}
    (W₀ : ClassicalWPSource Source)
    (S : ClassicalWPTypeSource Source g n hStable)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L S.markingGroup)
    (a : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a)
    {B : BorderedGeometry.{u, v}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

include W₀ l₀ l Act ha

theorem actual_ordered_descriptor_simplex_card
    (D : MulticurveCutData n r) (I : (orderedReferenceDescriptor S l₀ a ha).Isomorphism D)
    (b : ℝ) :
    positiveOrderedWordTest S.markingGroup (fun i => (a i).deck) ((simplex r b).indicator
      (fun _ => (1 : ℝ≥0∞))) (BorderedWP.toModuli ρ) =
    (Nat.card {β : {γ : Fin r → B.curves.Primitive //
      (∀ i, B.curves.trace (γ i) ⊆ intrinsicInterior B) ∧
      markedOrderedDescriptor S l₀ D
        (fun i => referenceWordClass (primitiveReferenceWord ρ C (γ i)))} //
          (∑ i, B.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  have h : markedOrderedDescriptor S l₀ D =
      fun x => x ∈ MulAction.orbit (MappingClass S.referencePeripheral S.markingGroup)
        (fun i => referenceWordClass (a i).deck) := by
    funext x
    exact propext (marked_ordered_descriptor_iff_orbit W₀ S l₀ a ha D I x)
  rw [h]
  exact actual_interior_word_simplex_card S L ρ l₀ l S.markingGroup Act a ha C b

end WP.V5.Local.BorderedSource
