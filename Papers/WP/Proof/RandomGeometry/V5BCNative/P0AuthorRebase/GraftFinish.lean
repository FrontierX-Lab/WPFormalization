import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftJoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeTerm
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.InfiniteLaw

/-! A probability bound for the marked terms gives the exact joint source law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open RootCone
open scoped ENNReal

theorem seedTrajectory_integral (S : ClassicalSpineSource FixedCutProduct.halfType)
    (A : Trajectory → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ v, A v ∂(sourceSeedLaw S).map seedTrajectory) =
      ∑' s : Shape, markedTerm S 0 s A := by
  have hq := ordinaryQ_pos
  have hh : 0 < H (Real.pi / 2) := by
    rw [← Common.legacy_H]
    exact WP.V5.BC.criticalH_pos _ ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hmass : (authorRootRaw univ)⁻¹ =
      ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ := by
    rw [authorRootRaw_mass, ← ENNReal.ofReal_inv_of_pos (div_pos hq hh),
      inv_div, ENNReal.ofReal_div_of_pos hq]
  rw [lintegral_map hA measurable_seedTrajectory,
    lintegral_sourceSeedLaw S (fun z => A (seedTrajectory z)) (hA.comp measurable_seedTrajectory),
    hmass]
  simp_rw [markedTerm,chamber_red]
  rw [ENNReal.tsum_mul_left]
  rfl

theorem seedTrajectory_law (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource FixedCutProduct.halfType)
    (h : ∀ A : Trajectory → ℝ≥0∞, Measurable A →
      (∑' s : Shape, markedTerm S 0 s A) ≤ ∫⁻ v, A v ∂infiniteLaw 0) :
    (sourceSeedLaw S).map seedTrajectory = sourceTrajectoryLaw rootType S0 := by
  have he : infiniteLaw 0 = sourceTrajectoryLaw rootType S0 := by
    have h0 : H rootType.val = 1 :=
      (legacy_H 0).symm.trans WP.V5.BC.criticalH_zero
    exact (infiniteLaw_eq rootType S0).trans (by rw [h0, ENNReal.ofReal_one, one_smul])
  let _ : IsProbabilityMeasure ((sourceSeedLaw S).map seedTrajectory) :=
    (Measure.isProbabilityMeasure_map_iff measurable_seedTrajectory.aemeasurable).mpr
      (sourceSeedLaw_probability S)
  let _ : IsProbabilityMeasure (sourceTrajectoryLaw rootType S0) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr S0.isProbability
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro B hB
  have hm : Measurable (B.indicator (1 : Trajectory → ℝ≥0∞)) := measurable_const.indicator hB
  have hh := (seedTrajectory_integral S _ hm).trans_le (h _ hm)
  rwa [lintegral_indicator_one hB,he,lintegral_indicator_one hB] at hh

theorem prior_of_marked_le (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource FixedCutProduct.halfType)
    (h : ∀ A : Trajectory → ℝ≥0∞, Measurable A →
      (∑' s : Shape, markedTerm S 0 s A) ≤ ∫⁻ v, A v ∂infiniteLaw 0) :
    PriorAuthorRootFactorization S0 S :=
  prior_of_trajectory S0 S (seedTrajectory_law S0 S h)

end WP.V5.Brownian.BC.P0AuthorRebase
