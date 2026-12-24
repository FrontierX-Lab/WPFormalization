import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FNCuffCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistOriginMeasure

/-! Apply the one-cuff calculation on the actual marked charts and keep
the entire Lebesgue factor of the common physical twists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Joint WP.V5.Local.Representation

namespace WP.V5.BoundaryRelabelProposal

/-- The exact common-twist covariance and base measure suffice at
the level of measurable physical coordinates. -/
theorem positiveCoordinateMeasure_preserved_of_single_cuff_transport
    {g n : ℕ} (i : Fin (pantsDimension g n))
    (H : PositiveFNDomain g n → PositiveFNDomain g n) (hH : Measurable H)
    (U : FNCuffCoordinates i → FNCuffCoordinates i) (hU : Measurable U)
    (hChart : ∀ p : PositiveFNDomain g n,
      U (fnCuffCoordinates i p.val) =
        fnCuffCoordinates i (H p).val)
    (hCommon : ∀ x s (j : {j // j ≠ i}) t,
      U (x,s+Pi.single j t) = ((U (x,s)).1,(U (x,s)).2+Pi.single j t))
    (hBase : let μ : Measure ((OtherCuffVector i × ℝ) × ℝ) :=
      volume.restrict {p | (∀ j, 0 < p.1.1 j) ∧ 0 < p.1.2}
      MeasurePreserving (fun x => (U (x,0)).1) μ μ) :
    MeasurePreserving H (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let ν : Measure (PositiveFNDomain g n) := positiveCoordinateMeasure g n
  let μ : Measure ((OtherCuffVector i × ℝ) × ℝ) :=
    volume.restrict {p | (∀ j, 0 < p.1.1 j) ∧ 0 < p.1.2}
  let a : PositiveFNDomain g n → FNCuffCoordinates i :=
    fnCuffCoordinates i ∘ Subtype.val
  let hEmbed : MeasurableEmbedding a := (fnCuffCoordinates i).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet)
  have hAmap : Measure.map a ν = μ.prod volume :=
    map_positiveCoordinateMeasure_fnCuffCoordinates_prod i
  have hMP := measurePreserving_of_common_cuff_twist_covariance μ μ U hU hCommon hBase
  have hComp : a ∘ H = U ∘ a := funext fun p => (hChart p).symm
  refine ⟨hH,hEmbed.map_injective ?_⟩
  rw [Measure.map_map hEmbed.measurable hH,hComp,
    ← Measure.map_map hU hEmbed.measurable,hAmap,hMP.map_eq]

theorem actual_bordered_markedFNMeasure_preserved_of_single_cuff_transport
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P₀ : PeripheralSystem R.val n}
    {D₀ D₁ : ReferencePants R P₀ g} {L₀ L₁ : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L₀)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ L₁)
    (T : BorderedWP.MarkedClass P₀ L₀ ≃ₜ BorderedWP.MarkedClass P₀ L₁)
    (i : Fin (pantsDimension g n))
    (U : FNCuffCoordinates i → FNCuffCoordinates i) (hU : Measurable U)
    (hChart : ∀ p : PositiveFNDomain g n,
      U (fnCuffCoordinates i p.val) =
        fnCuffCoordinates i (((C₀.chart.symm.trans T).trans C₁.chart) p).val)
    (hCommon : ∀ x s (j : {j // j ≠ i}) t,
      U (x,s+Pi.single j t) = ((U (x,s)).1,(U (x,s)).2+Pi.single j t))
    (hBase : let μ : Measure ((OtherCuffVector i × ℝ) × ℝ) :=
      volume.restrict {p | (∀ j, 0 < p.1.1 j) ∧ 0 < p.1.2}
      MeasurePreserving (fun x => (U (x,0)).1) μ μ) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  apply bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ T
  exact positiveCoordinateMeasure_preserved_of_single_cuff_transport i _
    ((C₀.chart.symm.trans T).trans C₁.chart).continuous.measurable U hU hChart hCommon hBase

#print axioms positiveCoordinateMeasure_preserved_of_single_cuff_transport
#print axioms actual_bordered_markedFNMeasure_preserved_of_single_cuff_transport

end WP.V5.BoundaryRelabelProposal
