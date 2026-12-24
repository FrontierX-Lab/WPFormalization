import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceOrbifold
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricPantsPaths

/-! Recover the complete-cusped marked measure and its local orbifold
identities from the physical zero slice of the same original representations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : FN.PeripheralSystem R.val n}
  {D : FN.ReferencePants R P g} {M : GeometricMarkingGroup P}

/-- The recovered cusp chart has exactly the original marked physical measure
under the zero-slice homeomorphism. -/
theorem actual_cofinite_markedFNMeasure_of_zero_slice (F : ClassicalFNCoordinates D (fun _ => 0)) :
    MeasurePreserving (actualZeroSliceIdentification P).marked
      (markedFNMeasure F) (FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F)) := by
  have h := actual_zero_slice_markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F)
  simpa only [markedFNMeasure, actualZeroSliceCoordinates_cofinite_chart] using h

/-- Invariance for the actual marked action passes from the physical zero slice
to the complete-cusped measure via the same holonomies. -/
theorem actual_cofinite_marked_WP_of_zero_slice_invariance
    (F : ClassicalFNCoordinates D (fun _ => 0)) (M : GeometricMarkingGroup P)
    (hInv : ∀ a : MappingClass P M, MeasurePreserving
      (move P (fun _ => 0) (actualBorderedInversePrecompositionAction P (fun _ => 0) M) a)
      (markedFNMeasure F) (markedFNMeasure F)) :
    ∀ a : MappingClass P M, MeasurePreserving
      (WPSource.move P (WPSource.actualInversePrecompositionAction P M) a)
      (FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F))
      (FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F)) := by
  intro a
  let W := (actualZeroSliceIdentification P).marked
  let m := markedFNMeasure F
  let b := move P (fun _ => 0) (actualBorderedInversePrecompositionAction P (fun _ => 0) M) a
  let c := WPSource.move P (WPSource.actualInversePrecompositionAction P M) a
  have hW := actual_cofinite_markedFNMeasure_of_zero_slice F
  have hc : Measurable c :=
    ((WPSource.actualInversePrecompositionAction P M).continuous a).measurable
  refine ⟨hc,?_⟩
  change (FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F)).map c = _
  rw [← hW.map_eq]
  change (m.map W).map c = m.map W
  rw [Measure.map_map hc hW.measurable, show c ∘ W = W ∘ b from
    funext (fun x => (actual_zero_slice_marking_action M a x).symm),
    ← Measure.map_map hW.measurable (hInv a).measurable, (hInv a).map_eq]

/-- Actual elementary paths prove cusp marked invariance from physical
coordinate charts, with no prior WP source data. -/
theorem actual_cofinite_marked_WP_of_geometric_pants_paths
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F : ClassicalFNCoordinates D (fun _ => 0)) (M : GeometricMarkingGroup P)
    (hCharts : ∀ E : FN.ReferencePants R P g,
      Nonempty (WP.V5.BoundaryRelabelProposal.MeasurablePhysicalFNCoordinates E (fun _ => 0)))
    (hPaths : ∀ (a : M.geometricAut) (E : FN.ReferencePants R P g),
      (∀ i, (E.axis i).deck = a.val (D.axis i).deck) →
        Relation.ReflTransGen (WP.V5.BoundaryRelabelProposal.OriginalGeometricPantsMove l) D E) :
    ∀ a : MappingClass P M, MeasurePreserving
      (WPSource.move P (WPSource.actualInversePrecompositionAction P M) a)
      (FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F))
      (FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F)) :=
  actual_cofinite_marked_WP_of_zero_slice_invariance F M
    (WP.V5.BoundaryRelabelProposal.actual_marked_WP_invariant_of_reference_geometric_pants_paths
      l F M hCharts hPaths)

/-- Transport the entire physical zero-slice orbifold atlas to the complete
cusped source, including its local restrictions and full stabilizer factors. -/
theorem actual_cofinite_orbifold_charts_of_zero_slice {X : Type*} [MeasurableSpace X]
    (F : ClassicalFNCoordinates D (fun _ => 0)) (M : GeometricMarkingGroup P)
    (e : FN.UnmarkedClass P ≃ᵐ X) (μ : Measure X)
    (O : OrbifoldMeasureCharts P F M (actualBorderedInversePrecompositionAction P (fun _ => 0) M)
      (μ.map ((actualZeroSliceIdentification P).moduli.toMeasurableEquiv.trans e).symm)) :
    Nonempty (WPSource.OrbifoldMeasureCharts P (cofiniteCoordinatesOfActualZeroSlice F)
      M (WPSource.actualInversePrecompositionAction P M) e μ) := by
  let Z := actualZeroSliceIdentification P
  let W := Z.marked
  let E := Z.moduli.toMeasurableEquiv.trans e
  let B := actualBorderedInversePrecompositionAction P (fun _ => 0) M
  let C := WPSource.actualInversePrecompositionAction P M
  let Q := forgetMarking P (fun _ => 0)
  let q := quotientToModuli P e
  let m := markedFNMeasure F
  let m₀ := FN.markedFNMeasure (cofiniteCoordinatesOfActualZeroSlice F)
  let ν := μ.map E.symm
  let U (i : ℕ) := W '' O.domain i
  have hW : Measurable W := W.continuous.measurable
  have hWMap : m.map W = m₀ := (actual_cofinite_markedFNMeasure_of_zero_slice F).map_eq
  have hQ : Measurable Q := measurable_forgetMarking P (fun _ => 0)
  have hq : Measurable q := measurable_quotientToModuli P e
  have hν : ν.map E = μ := E.map_map_symm
  have hAct (a : MappingClass P M) (x : MarkedClass P (fun _ => 0)) :
      W (move P (fun _ => 0) B a x) = WPSource.move P C a (W x) :=
    actual_zero_slice_marking_action M a x
  have hForget (x : MarkedClass P (fun _ => 0)) : q (W x) = E (Q x) :=
    (congrArg e (actual_zero_slice_forgetMarking x)).symm
  have hStab (i : ℕ) : WPSource.actualStabilizer P C (W (O.centre i)) =
      actualStabilizer P (fun _ => 0) B (O.centre i) := by
    ext a
    change WPSource.move P C a (W (O.centre i)) = W (O.centre i) ↔
      move P (fun _ => 0) B a (O.centre i) = O.centre i
    rw [← hAct, W.injective.eq_iff]
  have hMove (i : ℕ) (a : MappingClass P M) :
      WPSource.move P C a '' U i = W '' (move P (fun _ => 0) B a '' O.domain i) := by
    rw [show U i = W '' O.domain i from rfl, image_image, image_image]
    congr 1
    exact funext (fun x => (hAct a x).symm)
  have hQSet (i : ℕ) : q '' U i = E '' (Q '' O.domain i) := by
    rw [show U i = W '' O.domain i from rfl, image_image, image_image]
    congr 1
    exact funext hForget
  have hImage (i : ℕ) : MeasurableSet (q '' U i) := by
    rw [hQSet]
    exact E.measurableEmbedding.measurableSet_image.mpr (O.image_measurable i)
  have hCover : (⋃ i, q '' U i) = univ := by
    simp_rw [hQSet]
    rw [← image_iUnion, O.cover, image_univ_of_surjective E.surjective]
  refine ⟨{
    centre := fun i => W (O.centre i)
    domain := U
    domain_open := fun i => W.isOpenMap _ (O.domain_open i)
    centre_mem := fun i => mem_image_of_mem _ (O.centre_mem i)
    stabilizer_finite := fun i => (hStab i).symm ▸ O.stabilizer_finite i
    invariant := fun i a => ?_
    separated := fun i a ha => ?_
    image_measurable := hImage
    cover := hCover
    marked_invariant := actual_cofinite_marked_WP_of_zero_slice_invariance F M O.marked_invariant
    measure_eq := fun i => ?_
  }⟩
  · change WPSource.move P C a.val '' U i = U i
    rw [hMove, O.invariant i ⟨a.val,hStab i ▸ a.property⟩]
  · change Disjoint (WPSource.move P C a '' U i) (U i)
    rw [hMove]
    exact (disjoint_image_iff W.injective).mpr
      (O.separated i a (fun h => ha ((hStab i).symm ▸ h)))
  · change μ.restrict (q '' U i) =
      ((Nat.card (WPSource.actualStabilizer P C (W (O.centre i))) : ℝ≥0∞)⁻¹) •
        (m₀.restrict (U i)).map q
    have hPreimage : E ⁻¹' (q '' U i) = Q '' O.domain i := by
      rw [hQSet, preimage_image_eq _ E.injective]
    have hU : MeasurableSet (U i) := (W.isOpenMap _ (O.domain_open i)).measurableSet
    have hRestrict : (m.restrict (O.domain i)).map W = m₀.restrict (U i) := by
      rw [← hWMap, Measure.restrict_map hW hU, show U i = W '' O.domain i from rfl,
        preimage_image_eq _ W.injective]
    calc
      μ.restrict (q '' U i) = (ν.map E).restrict (q '' U i) :=
        congrArg (fun μ' : Measure X => μ'.restrict (q '' U i)) hν.symm
      _ = _ := by
        rw [Measure.restrict_map E.measurable (hImage i), hPreimage, O.measure_eq,
          hStab, Measure.map_smul _ E.measurable.aemeasurable, Measure.map_map E.measurable hQ,
          ← show q ∘ W = E ∘ Q from funext hForget, ← Measure.map_map hq hW, hRestrict]

end WP.V5.Local.BorderedWP
