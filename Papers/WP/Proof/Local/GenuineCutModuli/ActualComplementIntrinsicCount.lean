import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementInteriorLift

/-! Read the marked word count as the cardinal of a finite set of actual interior curves. -/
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
    (S : ClassicalWPTypeSource Source g n hStable)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : GeometricMarkingGroup S.referencePeripheral)
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L M)
    (a : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a)
    {B : BorderedGeometry.{u, v}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

include l₀ l Act ha

local notation "Words" => MulAction.orbit (MappingClass S.referencePeripheral M)
  (fun i => referenceWordClass (a i).deck)
local notation "interiorTuples" => {β : Fin r → B.curves.Primitive //
  (∀ i, B.curves.trace (β i) ⊆ intrinsicInterior B) ∧
    (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) ∈ Words}

set_option maxHeartbeats 3500000 in
-- The orbit is evaluated at a given representation and fixed original core realization.
theorem actual_interior_word_equiv :
    ∃ f : interiorTuples ≃ Words, ∀ β,
      (f β).val = (fun i => referenceWordClass (primitiveReferenceWord ρ C (β.val i))) ∧
      (∀ i, SimpleTrace B (β.val i) ∧
        B.curves.length (β.val i) = referenceWordLength ρ ((f β).val i)) ∧
      Pairwise (fun i j => Disjoint (B.curves.trace (β.val i)) (B.curves.trace (β.val j))) := by
  let f : interiorTuples → Words := fun β => ⟨_, β.property.2⟩
  have hij : Injective f := by
    intro β δ he
    apply Subtype.ext
    funext i
    exact (primitiveReferenceWord_class_eq_iff ρ C _ _).mpr
      ((referenceWordClass_eq_iff _ _).mp (congrFun (congrArg Subtype.val he) i))
  have hreal := actual_complement_native_ordered_word_unique S L ρ l₀ l M Act a ha C
  have hsur : Surjective f := by
    intro w
    obtain ⟨β, ⟨hw, hi, _⟩, _⟩ := hreal w
    refine ⟨⟨β, fun i => (hi i).2.1, ?_⟩, Subtype.ext (funext hw)⟩
    exact (funext hw).symm ▸ w.property
  refine ⟨Equiv.ofBijective f ⟨hij, hsur⟩, ?_⟩
  intro β
  obtain ⟨δ, ⟨hw, hi, hd⟩, _⟩ := hreal (f β)
  have he : δ = β.val := by
    funext i
    exact (primitiveReferenceWord_class_eq_iff ρ C _ _).mpr
      ((referenceWordClass_eq_iff _ _).mp (hw i))
  subst δ
  exact ⟨rfl, fun i => ⟨(hi i).1, (hi i).2.2⟩, hd⟩

set_option maxHeartbeats 3500000 in
-- The finite native short-curve set bounds every coordinate of the simplex.
theorem actual_interior_word_simplex_card (b : ℝ) :
    positiveOrderedWordTest M (fun i => (a i).deck) ((simplex r b).indicator
      (fun _ => (1 : ℝ≥0∞))) (BorderedWP.toModuli ρ) =
    (Nat.card {β : interiorTuples // (∑ i, B.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  classical
  obtain ⟨f, hf⟩ := actual_interior_word_equiv S L ρ l₀ l M Act a ha C
  let U : Set interiorTuples := {β | (∑ i, B.curves.length (β.val i)) ≤ b}
  have hpos (β : B.curves.Primitive) : 0 ≤ B.curves.length β :=
    (B.curves.representative β).period_pos.le
  let j : U → (Fin r → (B.curves.short b : Set B.curves.Primitive)) := fun β i =>
    ⟨β.val.val i, (B.curves.mem_short b _).mpr
      ((Finset.single_le_sum (f := fun i => B.curves.length (β.val.val i))
        (fun i _ => hpos _) (Finset.mem_univ i)).trans β.property)⟩
  have : Finite U := Finite.of_injective j (fun β δ h =>
    Subtype.ext (Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i)))))
  let _ := Fintype.ofFinite U
  rw [positive_ordered_word_readout, ← f.tsum_eq]
  have ht : (∑' _β : U, (1 : ℝ≥0∞)) = (Nat.card U : ℝ≥0∞) := by
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  change _ = (Nat.card U : ℝ≥0∞)
  rw [← ht, tsum_subtype U (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun β => ?_
  have he : (fun i => referenceWordLength ρ ((f β).val i)) =
      (fun i => B.curves.length (β.val i)) := funext fun i => ((hf β).2.1 i).2.symm
  rw [he]
  have hm : (fun i => B.curves.length (β.val i)) ∈ simplex r b ↔ β ∈ U :=
    ⟨fun h => h.2, fun h => ⟨fun _ => hpos _, h⟩⟩
  simp only [Set.indicator, hm]

end WP.V5.Local.BorderedSource
