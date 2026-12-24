import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoarseCurvature
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The residual groups of the two normalized short-cubic charts and the stabilizer at a point. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory WP.Geometry.FubiniStudy
open scoped ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private theorem rescalingPower_eq_one_of_fixed {z : ℂ} (hz : z ≠ 0) {u : ℂˣ} {n : ℕ}
    (h : (u : ℂ) ^ n * z = z) : (u : ℂ) ^ n = 1 :=
  mul_right_cancel₀ hz (h.trans (one_mul z).symm)

/-- The entire residual group in the original `A = 1` normalized chart has order four. -/
theorem markedFourthChart_rescaling_card :
    Nat.card {u : ℂˣ // (u : ℂ) ^ 4 * (1 : ℂ) = 1} = 4 := by
  calc
    _ = Nat.card (rootsOfUnity 4 ℂ) :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun u => by
        simp only [mul_one, mem_rootsOfUnity']))
    _ = 4 := Complex.card_rootsOfUnity 4

/-- The entire residual group in the original `B = 1` normalized chart has order six. -/
theorem markedSixthChart_rescaling_card :
    Nat.card {u : ℂˣ // (u : ℂ) ^ 6 * (1 : ℂ) = 1} = 6 := by
  calc
    _ = Nat.card (rootsOfUnity 6 ℂ) :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun u => by
        simp only [mul_one, mem_rootsOfUnity']))
    _ = 6 := Complex.card_rootsOfUnity 6

/-- At two nonzero coefficients the original weight-four and weight-six scalings
fix the pair exactly for the order-two subgroup. -/
theorem markedShortCoefficient_rescaling_fixed_iff {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (u : ℂˣ) :
    ((u : ℂ) ^ 4 * A = A ∧ (u : ℂ) ^ 6 * B = B) ↔ u ∈ rootsOfUnity 2 ℂ := by
  rw [mem_rootsOfUnity']
  constructor
  · rintro ⟨h₄, h₆⟩
    have p₄ := rescalingPower_eq_one_of_fixed hA h₄
    have p₆ := rescalingPower_eq_one_of_fixed hB h₆
    calc
      (u : ℂ) ^ 2 = (u : ℂ) ^ 4 * (u : ℂ) ^ 2 := by rw [p₄, one_mul]
      _ = (u : ℂ) ^ 6 := by ring
      _ = 1 := p₆
  · intro h₂
    constructor
    · rw [show (u : ℂ) ^ 4 = ((u : ℂ) ^ 2) ^ 2 by ring, h₂, one_pow, one_mul]
    · rw [show (u : ℂ) ^ 6 = ((u : ℂ) ^ 2) ^ 3 by ring, h₂, one_pow, one_mul]

/-- Pairwise stabilizers retain the generic automorphisms of order two. -/
theorem markedShortCoefficient_rescaling_fixed_card {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    Nat.card {u : ℂˣ // (u : ℂ) ^ 4 * A = A ∧ (u : ℂ) ^ 6 * B = B} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (markedShortCoefficient_rescaling_fixed_iff hA hB))]
  exact Complex.card_rootsOfUnity 2

/-- Both normalized charts use the order of the actual residual unit group in the
curvature measure already identified on the common coarse coordinate. -/
theorem markedCoefficientCurvatureMeasure_residual_orders :
    ((Nat.card {u : ℂˣ // (u : ℂ) ^ 4 * (1 : ℂ) = 1} : ℝ≥0∞)⁻¹ •
      (normalizedCotangentChartMeasure 2).map (fun b => markedShortCoarseReadout 1 b) =
      markedCoefficientCurvatureMeasure) ∧
    ((Nat.card {u : ℂˣ // (u : ℂ) ^ 6 * (1 : ℂ) = 1} : ℝ≥0∞)⁻¹ •
      (normalizedCotangentChartMeasure 3).map (fun a => markedShortCoarseReadout a 1) =
      markedCoefficientCurvatureMeasure) := by
  constructor
  · rw [markedFourthChart_rescaling_card, markedCoefficientCurvatureMeasure_eq_fourth]
    simp only [markedShortCoarseReadout_fourthChart, fourthChartCurvatureOnProjectiveLine,
      Nat.cast_ofNat]
  · rw [markedSixthChart_rescaling_card, markedCoefficientCurvatureMeasure_eq_fourth,
      normalizedCotangentChartCurvatures_agree]
    simp only [sixthNormalizedCoarseReadout, sixthChartCurvatureOnProjectiveLine, Nat.cast_ofNat]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
