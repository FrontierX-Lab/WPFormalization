import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldProbability
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsOrbifoldMass
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceOrbifold

/-! The actual probability measure respects the physical zero-slice
identification and its exact orbifold normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : FN.PeripheralSystem R.val n}
  {D : FN.ReferencePants R P g} {M : GeometricMarkingGroup P}

set_option maxHeartbeats 900000 in
-- Both probabilities use the same original complete-cusped orbifold measure.
/-- Normalization of the original finite WP measure commutes with the
actual zero-boundary moduli identification, including its stabilizer weights. -/
theorem actual_zero_slice_normalized_wp_probability {X : Type*} [MeasurableSpace X]
    (F : FN.ClassicalFNCoordinates D) (C : WPSource.InversePrecompositionAction P M)
    (e : FN.UnmarkedClass P ≃ᵐ X) (μ : Measure X)
    (O : WPSource.OrbifoldMeasureCharts P F M C e μ)
    (hFinite : μ univ ≠ ⊤) :
    let E := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv.trans e
    let ν := μ.map E.symm
    IsProbabilityMeasure ((ν univ)⁻¹ • ν) ∧
      IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      MeasurePreserving E ((ν univ)⁻¹ • ν) ((μ univ)⁻¹ • μ) := by
  intro E ν
  obtain ⟨B⟩ := actual_zero_slice_orbifold_charts F C e μ O
  have hMap : ν.map E = μ := E.map_map_symm
  have hMass : ν univ = μ univ := by
    calc
      _ = (ν.map E) univ := by
        symm
        rw [Measure.map_apply E.measurable MeasurableSet.univ,preimage_univ]
      _ = _ := congrArg (fun m : Measure X => m univ) hMap
  have hP := orbifoldMeasureCharts_normalized_probability B (hMass.trans_ne hFinite)
  have hPr : MeasurePreserving E ((ν univ)⁻¹ • ν) ((μ univ)⁻¹ • μ) := by
    refine ⟨E.measurable,?_⟩
    rw [Measure.map_smul _ E.measurable.aemeasurable,hMap,hMass]
  refine ⟨hP,isProbabilityMeasure_iff.mpr ?_,hPr⟩
  rw [← hPr.map_eq,Measure.map_apply E.measurable MeasurableSet.univ,preimage_univ]
  exact hP.measure_univ

/-- The original labeled three-holed sphere has a Dirac probability
on its actual sole unmarked point after the exact orbifold normalization. -/
theorem actual_pants_normalized_wp_probability_dirac
    {P : FN.PeripheralSystem R.val 3} {D : FN.ReferencePants R P 0}
    {L : Fin 3 → ℝ} (F : ClassicalFNCoordinates D L)
    {M : GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν) :
    ((ν univ)⁻¹ • ν) = Measure.dirac (forgetMarking P L (O.centre 0)) := by
  let I := Fin (pantsDimension 0 3)
  let : IsEmpty I := by
    change IsEmpty (Fin (pantsDimension 0 3))
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  let : IsEmpty (Fin (pantsDimension 0 3)) := ‹IsEmpty I›
  let : Subsingleton (FNCoordinateSpace 0 3) := by unfold FNCoordinateSpace; infer_instance
  let : Subsingleton (MarkedClass P L) :=
    ⟨fun x y => F.chart.injective (Subsingleton.elim (F.chart x) (F.chart y))⟩
  let p := forgetMarking P L (O.centre 0)
  have hPoint (q : Moduli P L) : q = p := by
    obtain ⟨r,rfl⟩ := Quot.exists_rep q
    exact congrArg (forgetMarking P L) (Subsingleton.elim (toMarkedClass r) (O.centre 0))
  let H := actualStabilizer P L B (O.centre 0)
  let : Finite H := O.stabilizer_finite 0
  have hCard : (Nat.card H : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hMass : ν univ = (Nat.card H : ℝ≥0∞)⁻¹ := actual_pants_orbifold_mass F O
  have hP := orbifoldMeasureCharts_normalized_probability O
    (hMass.trans_ne (ENNReal.inv_ne_top.mpr hCard))
  apply Measure.ext
  intro S hS
  rw [Measure.dirac_apply' p hS]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    have hU : S = univ := eq_univ_of_forall fun x => hPoint x ▸ hp
    rw [hU,hP.measure_univ]
    rfl
  · rw [indicator_of_notMem hp]
    have hE : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => hp (hPoint x ▸ hx))
    rw [hE,measure_empty]

end WP.V5.Local.BorderedWP
