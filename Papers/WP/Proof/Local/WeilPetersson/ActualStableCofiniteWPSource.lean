import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCofiniteSourceGenus
import Papers.WP.Proof.Local.WeilPetersson.ActualPositiveReferencePeripherals
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPProbabilityFamily
import Papers.WP.Proof.Local.DisjointCarriers.ActualStableReferencePants

/-! Every stable original all-zero boundary face has its own finite WP
measure, Borel original cofinite source groups, and literal labelled cusp
charts on the canonical source group of the same complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Stage1.NativeQuotient WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal
open WP.V5.Stage1.DisjointCarriers (exists_actual_reference_pants_with_cuff_lengths)

private def referenceInclusion {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : FN.MarkedRepresentation P := by
  let ρ : Representation R := ⟨(Deck R.val).subtype⟩
  have hRange : ρ.hom.range = Deck R.val := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a,ha⟩,rfl⟩
  let hd : DiscreteTopology ρ.hom.range := hRange.symm ▸ R.val.property.1
  let ht : TorsionFree ρ.hom.range := hRange.symm ▸ R.val.property.2
  have hImage : representationImage R ρ hd ht = R.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hRange
  exact ⟨ρ,⟨Subtype.val_injective,hd,ht,hImage.symm ▸ R.property,fun _ => Iff.rfl,
    ⟨Homeomorph.refl ℍ,isotopicToIdentity_refl,fun _ _ => rfl⟩⟩⟩

/-- The actual identity marking on the original cofinite reference group. -/
def original_cofinite_reference_inclusion {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : FN.MarkedRepresentation P :=
  referenceInclusion P

@[simp] theorem original_cofinite_reference_inclusion_holonomy
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (d : Deck R.val) :
    (original_cofinite_reference_inclusion P).val.hom d = (d : PSL2) := rfl

set_option maxHeartbeats 800000 in
-- The selected chart and its canonical source have dependent group and cusp fields.
/-- The canonical source surfaces of the stable cofinite WP probability
space carry the chosen Borel marked holonomies, the original physical
topology, and the literal original peripheral generators. -/
theorem exists_actual_stable_cofinite_WP_native_source_and_peripherals
    (g n : ℕ) (hs : WP.Stable g n) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
      (F : ClassicalFNCoordinates D) (μ : Measure (UnmarkedClass P)),
      Nonempty (OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (actualInversePrecompositionAction P (actualGeometricMarkingGroup P))
        (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ∃ (s : UnmarkedClass P → FN.MarkedRepresentation P)
        (C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n),
        Measurable s ∧ RightInverse s toUnmarkedClass ∧
        (∀ x, (C x).peripheral = markedImagePeripheral (s x)) ∧
        let Γ (x : UnmarkedClass P) : CofiniteSurfaceGroup :=
          ⟨FN.markedImage (s x),(s x).property.cofinite⟩
        let B (x : UnmarkedClass P) := actualCofiniteQuotientSource (Γ x) (C x)
        let h (x : UnmarkedClass P) := actualCofiniteQuotientSource_regularity (Γ x) (C x)
        Measurable (fun x => (sourceGroup (B x).surface (h x)).val) ∧
        (∀ x, (B x).genus = g ∧ (B x).cusps = n ∧ (B x).boundaries = 0) ∧
        ∀ ρ : FN.MarkedRepresentation P,
          let x := toUnmarkedClass ρ
          IsSameLabelledSource P ρ (sourceGroup (B x).surface (h x))
            (actualCofiniteQuotientSource_groupCusps (Γ x) (C x) (h x)).peripheral := by
  let ℓ : PositiveLengths (pantsDimension g n) := ⟨fun _ => 1,fun _ => zero_lt_one⟩
  obtain ⟨R,Q,E,_⟩ := exists_actual_reference_pants_with_cuff_lengths g n hs ℓ (fun _ => 0)
  obtain ⟨P,D,_,hPositive⟩ := exists_actual_positive_labelled_reference_pants E
  obtain ⟨F,μ,⟨O⟩,hPos,hFinite,hProb⟩ := exists_actual_reference_cofinite_WP_law D
  obtain ⟨s,hS,hQ,_⟩ := exists_borel_actual_cusp_source_of_orbifold_charts
    P F (referenceInclusion P) hPositive _ O
  let C (x : UnmarkedClass P) :=
    labelledCuspGeometryOfMarkedFN F (referenceInclusion P) hPositive (s x)
  have hPeripheral (x : UnmarkedClass P) : (C x).peripheral = markedImagePeripheral (s x) := rfl
  refine ⟨R,P,D,F,μ,⟨O⟩,hPos,hFinite,hProb,s,C,hS,hQ,hPeripheral,?_⟩
  dsimp only
  let Γ (x : UnmarkedClass P) : CofiniteSurfaceGroup :=
    ⟨FN.markedImage (s x),(s x).property.cofinite⟩
  refine ⟨measurable_actualCofiniteQuotientSource_group s hS C,fun x => ⟨?_,?_,?_⟩,?_⟩
  · exact actual_marked_cofiniteQuotientSource_genus D (s x) (C x)
  · exact actualCofiniteQuotientSource_cusps (Γ x) (C x)
  · exact actualCofiniteQuotientSource_boundaries (Γ x) (C x)
  · intro ρ
    let x := toUnmarkedClass ρ
    have hOrbit := (actualOrbitDictionary P _ _).mpr
      ((toUnmarkedClass_eq_iff_labelledImageEquivalent P _ _).mp (hQ x).symm)
    exact actualCofiniteQuotientSource_sameLabelledSource (Γ x) (C x)
      (actualCofiniteQuotientSource_regularity (Γ x) (C x)) ρ
      (sameLabelledSource_markedImage_of_markingOrbit hOrbit)

set_option maxHeartbeats 800000 in
-- The selected chart and its canonical source have dependent group and cusp fields.
/-- The canonical source surfaces of the stable cofinite WP probability
space carry precisely the chosen Borel marked holonomies, the original
physical topology, and the source cusp labels. -/
theorem exists_actual_stable_cofinite_WP_native_source (g n : ℕ) (hs : WP.Stable g n) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
      (F : ClassicalFNCoordinates D) (μ : Measure (UnmarkedClass P)),
      Nonempty (OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (actualInversePrecompositionAction P (actualGeometricMarkingGroup P))
        (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ∃ (s : UnmarkedClass P → FN.MarkedRepresentation P)
        (C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n),
        Measurable s ∧ RightInverse s toUnmarkedClass ∧
        let Γ (x : UnmarkedClass P) : CofiniteSurfaceGroup :=
          ⟨FN.markedImage (s x),(s x).property.cofinite⟩
        let B (x : UnmarkedClass P) := actualCofiniteQuotientSource (Γ x) (C x)
        let h (x : UnmarkedClass P) := actualCofiniteQuotientSource_regularity (Γ x) (C x)
        Measurable (fun x => (sourceGroup (B x).surface (h x)).val) ∧
        (∀ x, (B x).genus = g ∧ (B x).cusps = n ∧ (B x).boundaries = 0) ∧
        ∀ ρ : FN.MarkedRepresentation P,
          let x := toUnmarkedClass ρ
          IsSameLabelledSource P ρ (sourceGroup (B x).surface (h x))
            (actualCofiniteQuotientSource_groupCusps (Γ x) (C x) (h x)).peripheral := by
  obtain ⟨R,P,D,F,μ,hO,hPos,hFinite,hProb,s,C,hS,hQ,_hPeripheral,hSource⟩ :=
    exists_actual_stable_cofinite_WP_native_source_and_peripherals g n hs
  exact ⟨R,P,D,F,μ,hO,hPos,hFinite,hProb,s,C,hS,hQ,hSource⟩

end WP.V5.Local.WPSource
