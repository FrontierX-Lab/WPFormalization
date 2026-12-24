import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCommonCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! Normalize the physical twist origins jointly without changing the
original marked FN measure, quotient measure, or zero-slice dictionary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace WP.V5.Local.BorderedWP

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ}

/-- Two actual charts for the same physical cuff system give the same
complete marked measure for every choice of twist origins. -/
theorem markedFNMeasure_eq_of_same_physical_cuffs
    (C₀ C₁ : ClassicalFNCoordinates D L) : markedFNMeasure C₀ = markedFNMeasure C₁ := by
  have h := bordered_markedFNMeasure_preserved_of_signed_common_cuffs C₀ C₁
    (Homeomorph.refl (MarkedClass P L)) id (fun _ => rfl)
    (Equiv.refl (Fin (pantsDimension g n))) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun _ _ => rfl) (by intro ρ τ i t h; simpa using h)
  have hMap : (markedFNMeasure C₀).map (id : MarkedClass P L → MarkedClass P L) =
      markedFNMeasure C₁ := h.map_eq
  simpa only [Measure.map_id] using hMap

/-- Preserve every genuine local orbifold chart and its entire measure
while recalibrating the twist origins for the same physical cuffs. -/
def OrbifoldMeasureCharts.retargetSamePhysicalCuffs
    {C₀ C₁ : ClassicalFNCoordinates D L} {M : GeometricMarkingGroup P}
    {B : InversePrecompositionAction P L M} {μ : Measure (Moduli P L)}
    (O : OrbifoldMeasureCharts P C₀ M B μ) : OrbifoldMeasureCharts P C₁ M B μ where
  centre := O.centre
  domain := O.domain
  domain_open := O.domain_open
  centre_mem := O.centre_mem
  stabilizer_finite := O.stabilizer_finite
  invariant := O.invariant
  separated := O.separated
  image_measurable := O.image_measurable
  cover := O.cover
  marked_invariant a := by
    rw [← markedFNMeasure_eq_of_same_physical_cuffs C₀ C₁]
    exact O.marked_invariant a
  measure_eq i := by
    rw [← markedFNMeasure_eq_of_same_physical_cuffs C₀ C₁]
    exact O.measure_eq i

end WP.V5.Local.BorderedWP

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- The original auxiliary WP measure and its original moduli comparison
survive replacement by joint-compatible physical coordinates. The zero
coordinates still agree literally with the original complete source. -/
def ClassicalBorderedTypeSource.retargetSamePhysicalCuffs (D : ClassicalBorderedTypeSource S)
    (C : ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) → BorderedWP.ClassicalFNCoordinates S.pants L)
    (hZero : ∀ x : BorderedWP.MarkedClass S.referencePeripheral (fun _ => 0),
      (C (fun _ => 0) (fun _ => le_rfl)).chart x =
        (D.family.coordinates (fun _ => 0) (fun _ => le_rfl)).chart x) :
    ClassicalBorderedTypeSource S where
  family := {
    coordinates := C
    action := D.family.action
    measure := D.family.measure
    finite := D.family.finite
    charts := fun L hL => (D.family.charts L hL).retargetSamePhysicalCuffs
    zero := D.family.zero
    zero_coordinates := fun x => (hZero x).trans (D.family.zero_coordinates x)
    zero_action := D.family.zero_action
    zero_measure := D.family.zero_measure }
  toOriginal := D.toOriginal
  measure_preserving := D.measure_preserving
  zero_toOriginal := D.zero_toOriginal

end WP.V5.Local.BorderedSource
