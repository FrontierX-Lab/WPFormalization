import Papers.WP.Proof.Probability.Laplace.CountableCoordinates
import Papers.WP.Proof.Probability.PointMeasureLaplaceTests
import Papers.WP.Proof.Probability.PointMeasureTopology
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.Order.Group.MinMax

noncomputable section
namespace WP.Probability
open MeasureTheory Filter Set Topology
open scoped Topology CompactlySupported NNReal

abbrev NonnegativeCompactTest := {f : C_c(ℝ≥0, ℝ) // ∀ x, 0 ≤ f x}

/-- The actual nonnegative compact-test integral coordinates. -/
def nonnegativeCompactPairing (ξ : PointMeasure ℝ≥0) (f : NonnegativeCompactTest) : ℝ :=
  ∫ x, f.val x ∂ξ.toMeasure

private def positiveTest (f : C_c(ℝ≥0, ℝ)) : NonnegativeCompactTest :=
  ⟨f ⊔ 0, fun x => le_max_right (f x) 0⟩

private def recoverCompactPairing (p : NonnegativeCompactTest → ℝ) (f : C_c(ℝ≥0, ℝ)) : ℝ :=
  p (positiveTest f) - p (positiveTest (-f))

private theorem recoverCompactPairing_eq (ξ : PointMeasure ℝ≥0) (f : C_c(ℝ≥0, ℝ)) :
    recoverCompactPairing (nonnegativeCompactPairing ξ) f = ∫ x, f x ∂ξ.toMeasure := by
  change (∫ x, (positiveTest f).val x ∂ξ.toMeasure) -
    (∫ x, (positiveTest (-f)).val x ∂ξ.toMeasure) = _
  have hp : Integrable (fun x => (positiveTest f).val x) ξ.toMeasure :=
    (positiveTest f).val.continuous.integrable_of_hasCompactSupport (positiveTest f).val.hasCompactSupport
  have hm : Integrable (fun x => (positiveTest (-f)).val x) ξ.toMeasure :=
    (positiveTest (-f)).val.continuous.integrable_of_hasCompactSupport
      (positiveTest (-f)).val.hasCompactSupport
  rw [← integral_sub hp hm]
  congr 1
  funext x
  exact max_zero_sub_max_neg_zero_eq_self (f x)

theorem nonnegativeCompactPairing_isInducing : IsInducing nonnegativeCompactPairing := by
  have hc : Continuous nonnegativeCompactPairing := continuous_pi fun f =>
    pointMeasure_vague_test_continuous f.val
  have hr : Continuous recoverCompactPairing := continuous_pi fun f =>
    (continuous_apply (positiveTest f)).sub (continuous_apply (positiveTest (-f)))
  apply IsInducing.of_comp hc hr
  have he : recoverCompactPairing ∘ nonnegativeCompactPairing =
      (fun ξ : PointMeasure ℝ≥0 => fun f : C_c(ℝ≥0, ℝ) => ∫ x, f x ∂ξ.toMeasure) := by
    funext ξ f
    exact recoverCompactPairing_eq ξ f
  rw [he]
  exact ⟨rfl⟩

/-- Actual Laplace observables as compact interval coordinates. -/
def pointMeasureLaplaceCoordinates (ξ : PointMeasure ℝ≥0) (f : NonnegativeCompactTest) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨PoissonCluster.laplaceObservable f.val ξ,
    PoissonCluster.laplaceObservable_nonneg _ _,
    PoissonCluster.laplaceObservable_le_one _ f.property _⟩

theorem pointMeasureLaplaceCoordinates_isInducing : IsInducing pointMeasureLaplaceCoordinates := by
  have hexp : IsInducing (fun r : ℝ => Real.exp (-r)) :=
    Real.isOpenEmbedding_exp.isEmbedding.isInducing.comp
      (Homeomorph.neg ℝ).isEmbedding.isInducing
  have hpi : IsInducing (Pi.map (fun _ : NonnegativeCompactTest => fun r : ℝ => Real.exp (-r))) :=
    IsInducing.piMap fun _ => hexp
  have hreal : IsInducing (fun ξ : PointMeasure ℝ≥0 => fun f : NonnegativeCompactTest =>
      (pointMeasureLaplaceCoordinates ξ f : ℝ)) :=
    hpi.comp nonnegativeCompactPairing_isInducing
  have hcoe : IsInducing (fun p : NonnegativeCompactTest → Set.Icc (0 : ℝ) 1 =>
      fun f => (p f : ℝ)) := IsInducing.piMap fun _ => IsInducing.subtypeVal
  exact hcoe.of_comp_iff.mp hreal

/-- A countable collection of the original nonnegative compact tests still
induces the actual vague topology through its Laplace observables. -/
theorem exists_countable_laplaceCoordinates :
    ∃ J : Set NonnegativeCompactTest, J.Countable ∧
      IsInducing (fun ξ : PointMeasure ℝ≥0 => fun f : J =>
        pointMeasureLaplaceCoordinates ξ f.val) := by
  let : SecondCountableTopology (PointMeasure ℝ≥0) :=
    (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  exact exists_countable_isInducing_coordinates _ pointMeasureLaplaceCoordinates_isInducing

end WP.Probability
