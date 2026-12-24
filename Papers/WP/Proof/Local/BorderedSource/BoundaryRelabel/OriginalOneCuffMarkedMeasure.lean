import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOneCuffBaseMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedFNCuffMeasure

/-! Once the actual one-cuff transition has the physical reciprocal
derivatives, its original marked measure follows without additional
regularity in the common coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.Representation WP.V5.Local.Joint

/-- Pull the reciprocal density identity through a measurable
transition of the actual physical coordinates. -/
theorem coordinate_measure_of_reciprocal_fibres
    {g n : ℕ} (i : Fin (pantsDimension g n))
    (H : PositiveFNDomain g n ≃ᵐ PositiveFNDomain g n)
    (U : FNCuffCoordinates i ≃ᵐ FNCuffCoordinates i)
    (hChart : ∀ p : PositiveFNDomain g n,
      U (fnCuffCoordinates i p.val) =
        fnCuffCoordinates i (H p).val)
    (hCov : ∀ x s t, U (x,s+t) = ((U (x,s)).1,(U (x,s)).2+t))
    (hCommon : let B := commonTwistBaseEquiv U hCov
      ∀ p ∈ fnCuffPositiveBase i, (B p).1.1 = p.1.1)
    (d₀ d₁ : OtherCuffVector i × ℝ → ℝ → ℝ)
    (hD₀ : let B := commonTwistBaseEquiv U hCov
      ∀ x : OtherCuffVector i × ℝ, (x,0) ∈ fnCuffPositiveBase i →
        (∀ t, HasDerivAt (fun s => (B (x,s)).1.2) (d₀ x t) t) ∧
        Continuous (d₀ x) ∧ {t | d₀ x t = 0}.Subsingleton)
    (hD₁ : let B := commonTwistBaseEquiv U hCov
      ∀ x : OtherCuffVector i × ℝ, (x,0) ∈ fnCuffPositiveBase i →
        (∀ t, HasDerivAt (fun s => (B.symm (x,s)).1.2) (d₁ x t) t) ∧
        Continuous (d₁ x) ∧ {t | d₁ x t = 0}.Subsingleton)
    (hReciprocal : let B := commonTwistBaseEquiv U hCov
      ∀ p ∈ fnCuffPositiveBase i, |d₀ p.1 p.2| = |d₁ (B p).1 (B p).2|) :
    MeasurePreserving H (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let B := commonTwistBaseEquiv U hCov
  let A := fnCuffCoordinates i
  let S := fnCuffPositiveSet i
  let C := fnCuffPositiveBase i
  have hPositive (q : FNCoordinateSpace g n) : A q ∈ S ↔ q ∈ fnPositiveCone g n := by
    change q ∈ fnCuffCoordinates i ⁻¹' fnCuffPositiveSet i ↔ _
    rw [fnPositiveCone_eq_preimage_fnCuffPositiveSet i]
  have hRange : range (fun p : PositiveFNDomain g n => A p.val) = S := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact (hPositive p.val).mpr p.property
    · intro hx
      obtain ⟨q,rfl⟩ := A.surjective x
      exact ⟨⟨q,(hPositive q).mp hx⟩,rfl⟩
  have hS : U '' S = S := by
    rw [← hRange,← range_comp]
    have hEq : (fun p : PositiveFNDomain g n => U (A p.val)) = (fun p : PositiveFNDomain g n =>
          A p.val) ∘ H := funext hChart
    change range (fun p : PositiveFNDomain g n => U (A p.val)) = _
    rw [hEq,H.surjective.range_comp]
  have hBaseMem (p : FNCuffBase i) : B p ∈ C ↔ p ∈ C := by
    change U (p,0) ∈ S ↔ (p,0) ∈ S
    constructor
    · intro hp
      exact U.injective.mem_set_image.mp (hS.symm ▸ hp)
    · intro hp
      exact hS ▸ mem_image_of_mem U hp
  have hBaseDomain : B '' C = C := by
    ext y
    obtain ⟨x,rfl⟩ := B.surjective y
    rw [B.injective.mem_set_image]
    exact (hBaseMem x).symm
  have hB := actual_one_cuff_base_measurePreserving i B hBaseDomain hCommon d₀ d₁ hD₀ hD₁ hReciprocal
  exact positiveCoordinateMeasure_preserved_of_single_cuff_transport i H H.measurable U
    U.measurable hChart (fun x s j t => hCov x s (Pi.single j t)) hB

theorem original_one_cuff_marked_measure_of_reciprocal_fibres
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P₀ : PeripheralSystem R.val n}
    {D₀ D₁ : ReferencePants R P₀ g} {L₀ L₁ : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L₀)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ L₁)
    (T : BorderedWP.MarkedClass P₀ L₀ ≃ₜ BorderedWP.MarkedClass P₀ L₁)
    (i : Fin (pantsDimension g n))
    (U : FNCuffCoordinates i ≃ᵐ FNCuffCoordinates i)
    (hChart : ∀ p : PositiveFNDomain g n,
      U (fnCuffCoordinates i p.val) =
        fnCuffCoordinates i (((C₀.chart.symm.trans T).trans C₁.chart) p).val)
    (hCov : ∀ x s t, U (x,s+t) = ((U (x,s)).1,(U (x,s)).2+t))
    (hCommon : let B := commonTwistBaseEquiv U hCov
      ∀ p ∈ fnCuffPositiveBase i, (B p).1.1 = p.1.1)
    (d₀ d₁ : OtherCuffVector i × ℝ → ℝ → ℝ)
    (hD₀ : let B := commonTwistBaseEquiv U hCov
      ∀ x : OtherCuffVector i × ℝ, (x,0) ∈ fnCuffPositiveBase i →
        (∀ t, HasDerivAt (fun s => (B (x,s)).1.2) (d₀ x t) t) ∧
        Continuous (d₀ x) ∧ {t | d₀ x t = 0}.Subsingleton)
    (hD₁ : let B := commonTwistBaseEquiv U hCov
      ∀ x : OtherCuffVector i × ℝ, (x,0) ∈ fnCuffPositiveBase i →
        (∀ t, HasDerivAt (fun s => (B.symm (x,s)).1.2) (d₁ x t) t) ∧
        Continuous (d₁ x) ∧ {t | d₁ x t = 0}.Subsingleton)
    (hReciprocal : let B := commonTwistBaseEquiv U hCov
      ∀ p ∈ fnCuffPositiveBase i, |d₀ p.1 p.2| = |d₁ (B p).1 (B p).2|) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  apply bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ T
  exact coordinate_measure_of_reciprocal_fibres i
    ((C₀.chart.symm.trans T).trans C₁.chart).toMeasurableEquiv U hChart hCov
    hCommon d₀ d₁ hD₀ hD₁ hReciprocal

#print axioms coordinate_measure_of_reciprocal_fibres
#print axioms original_one_cuff_marked_measure_of_reciprocal_fibres

end WP.V5.BoundaryRelabelProposal
