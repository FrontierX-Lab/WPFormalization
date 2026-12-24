import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceCoordinates

/-! The actual zero-boundary charts carry the original full cusp orbifold
measure, with the same stabilizers, marked Lebesgue measure, and labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open Set MeasureTheory
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : FN.PeripheralSystem R.val n}
  {D : FN.ReferencePants R P g} {M : GeometricMarkingGroup P}

/-- The same original geometric marking is forgotten on both zero slices. -/
theorem actual_zero_slice_forgetMarking (x : MarkedClass P (fun _ => 0)) :
    (actualZeroSliceIdentification P).moduli (forgetMarking P (fun _ => 0) x) =
      WPSource.forgetMarking P ((actualZeroSliceIdentification P).marked x) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  rfl

/-- The zero-slice identification preserves the original marked physical
Fenchel–Nielsen measure. -/
theorem actual_zero_slice_markedFNMeasure (F : FN.ClassicalFNCoordinates D) :
    MeasurePreserving (actualZeroSliceIdentification P).marked
      (markedFNMeasure (actualZeroSliceCoordinates F)) (FN.markedFNMeasure F) := by
  let W := (actualZeroSliceIdentification P).marked
  refine ⟨W.continuous.measurable,?_⟩
  rw [markedFNMeasure, FN.markedFNMeasure, Measure.map_map W.continuous.measurable
    (actualZeroSliceCoordinates F).chart.symm.continuous.measurable]
  congr 1
  funext p
  exact W.apply_symm_apply (F.chart.symm p)

set_option maxHeartbeats 2200000 in
-- Transport includes the exact weight of the ineffective mapping-class kernel.
/-- The original complete-cusped orbifold atlas transports to the actual
bordered zero slice and to the pullback of the same full orbifold measure. -/
theorem actual_zero_slice_orbifold_charts {X : Type*} [MeasurableSpace X]
    (F : FN.ClassicalFNCoordinates D) (C : WPSource.InversePrecompositionAction P M)
    (e : FN.UnmarkedClass P ≃ᵐ X) (μ : Measure X) (O : WPSource.OrbifoldMeasureCharts P F M C e μ) :
    let E := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv.trans e
    Nonempty (OrbifoldMeasureCharts P (actualZeroSliceCoordinates F) M
      (actualBorderedInversePrecompositionAction P (fun _ => 0) M) (μ.map E.symm)) := by
  intro E
  let W := (actualZeroSliceIdentification P).marked
  let B := actualBorderedInversePrecompositionAction P (fun _ => 0) M
  let Q := forgetMarking P (fun _ => 0)
  let q := quotientToModuli P e
  let ν := μ.map E.symm
  let m := markedFNMeasure (actualZeroSliceCoordinates F)
  let m₀ := FN.markedFNMeasure F
  let centre (i : ℕ) := W.symm (O.centre i)
  let U (i : ℕ) := W ⁻¹' O.domain i
  have hQ : Measurable Q := measurable_forgetMarking P (fun _ => 0)
  have hq : Measurable q := measurable_quotientToModuli P e
  have hW : Measurable W := W.continuous.measurable
  have hWMap : m.map W = m₀ := (actual_zero_slice_markedFNMeasure F).map_eq
  have hAct (a : MappingClass P M) (x : MarkedClass P (fun _ => 0)) :
      W (move P (fun _ => 0) B a x) = WPSource.move P C a (W x) := by
    rw [C.eq_actual]
    exact actual_zero_slice_marking_action M a x
  have hForget (x : MarkedClass P (fun _ => 0)) : E (Q x) = q (W x) :=
    congrArg e (actual_zero_slice_forgetMarking x)
  have hStab (i : ℕ) : actualStabilizer P (fun _ => 0) B (centre i) =
      WPSource.actualStabilizer P C (O.centre i) := by
    ext a
    change move P (fun _ => 0) B a (centre i) = centre i ↔
      WPSource.move P C a (O.centre i) = O.centre i
    rw [← W.injective.eq_iff, hAct, show W (centre i) = O.centre i from W.apply_symm_apply _]
  have hDomain (i : ℕ) : W '' U i = O.domain i := image_preimage_eq _ W.surjective
  have hMoveSet (i : ℕ) (a : MappingClass P M) :
      W '' (move P (fun _ => 0) B a '' U i) = WPSource.move P C a '' O.domain i := by
    rw [image_image, ← hDomain, image_image]
    congr 1
    exact funext (hAct a)
  have hQSet (i : ℕ) : Q '' U i = E ⁻¹' (q '' O.domain i) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨W x,hx,(hForget x).symm⟩
    · rintro ⟨x,hx,hxp⟩
      refine ⟨W.symm x,?_,E.injective ?_⟩
      · change W (W.symm x) ∈ O.domain i
        rwa [W.apply_symm_apply]
      · rw [hForget, W.apply_symm_apply]
        exact hxp
  have hCov : (⋃ i, Q '' U i) = univ := by
    simp_rw [hQSet]
    rw [← preimage_iUnion, O.cover, preimage_univ]
  have hPres (a : MappingClass P M) : MeasurePreserving (move P (fun _ => 0) B a) m m := by
    have hMeas : Measurable (move P (fun _ => 0) B a) := (B.continuous a).measurable
    have hOrig : MeasurePreserving (WPSource.move P C a) m₀ m₀ := O.marked_invariant a
    refine ⟨hMeas, W.toMeasurableEquiv.measurableEmbedding.map_injective ?_⟩
    change (m.map (move P (fun _ => 0) B a)).map W = m.map W
    rw [Measure.map_map hW hMeas, show W ∘ move P (fun _ => 0) B a =
      WPSource.move P C a ∘ W from funext (hAct a),
      ← Measure.map_map hOrig.measurable hW, hWMap, hOrig.map_eq]
  refine ⟨{
    centre := centre
    domain := U
    domain_open := fun i => (O.domain_open i).preimage W.continuous
    centre_mem := fun i => by
      change W (W.symm (O.centre i)) ∈ O.domain i
      rw [W.apply_symm_apply]
      exact O.centre_mem i
    stabilizer_finite := fun i => hStab i ▸ O.stabilizer_finite i
    invariant := fun i a => by
      apply W.injective.image_injective
      rw [hMoveSet, hDomain]
      exact O.invariant i ⟨a.val, hStab i ▸ a.property⟩
    separated := fun i a ha => by
      apply (disjoint_image_iff W.injective).mp
      rw [hMoveSet, hDomain]
      exact O.separated i a (fun ha' => ha (hStab i ▸ ha'))
    image_measurable := fun i => by
      rw [hQSet]
      exact E.measurable (O.image_measurable i)
    cover := hCov
    marked_invariant := hPres
    measure_eq := fun i => ?_
  }⟩
  change ν.restrict (Q '' U i) =
    ((Nat.card (actualStabilizer P (fun _ => 0) B (centre i)) : ℝ≥0∞)⁻¹) •
      ((m.restrict (U i)).map Q)
  apply E.measurableEmbedding.map_injective
  rw [hQSet, ← Measure.restrict_map E.measurable (O.image_measurable i),
    show ν.map E = μ from E.map_map_symm, hStab,
    Measure.map_smul _ E.measurable.aemeasurable, Measure.map_map E.measurable hQ,
    show E ∘ Q = q ∘ W from funext hForget,
    ← Measure.map_map hq hW,
    show ((m.restrict (U i)).map W) = m₀.restrict (O.domain i) by
      rw [show U i = W ⁻¹' O.domain i from rfl,
        ← Measure.restrict_map hW (O.domain_open i).measurableSet, hWMap]]
  exact O.measure_eq i

end WP.V5.Local.BorderedWP
