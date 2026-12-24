import Papers.WP.Proof.Geometry.PositiveFrameSeparation
import Papers.WP.Proof.Geometry.FrameOrientation
import Papers.WP.Proof.Geometry.NormalizedCollarSeparation

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification

/-- Sharp standard-width separation for an arbitrary actual SL₂ frame.
All endpoint orders, central signs, and axis orientations are included.
The group is discrete and acts freely; the three axis nonintersection
conditions are the genuine geometric inputs still to be instantiated. -/
theorem standard_width_sum_le_frame_distance (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ) (P : SL(2, ℝ))
    (hB : P * diagonal b * P⁻¹ ∈ Γ ∨ -(P * diagonal b * P⁻¹) ∈ Γ)
    (h₀ : Disjoint (range axis) (range (conjugateAxis P)))
    (h₁ : Disjoint (range (conjugateAxis P)) (range (conjugateAxis (diagonal a * P))))
    (h₂ : Disjoint (range axis) (range (conjugateAxis (P * diagonal b * P⁻¹))))
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (a / 2)) + Real.arsinh (1 / Real.sinh (b / 2)) ≤
      dist (axis s) (conjugateAxis P t) := by
  have hC := frameSeparation_abs_gt_one Γ a b ha.ne' hb.ne' hA P hB h₀
  rcases lt_abs.mp hC with hC | hC
  · exact standard_width_sum_le_frame_distance_of_one_lt P hC a b ha hb h₁ h₂
      (abs_trace_ge_two_of_signed_mem Γ _ (signed_mem_mul_inv Γ _ _ hA hB)) s t
  · let Q := P * quarterTurn
    have hQ : 1 < frameSeparation Q := by
      dsimp only [Q]
      rw [frameSeparation_quarterTurn]
      exact hC
    have hB' : Q * diagonal b * Q⁻¹ ∈ Γ ∨ -(Q * diagonal b * Q⁻¹) ∈ Γ := by
      dsimp only [Q]
      rw [quarterTurn_frameTranslation]
      exact signed_mem_inv Γ _ hB
    have h₁' : Disjoint (range (conjugateAxis Q))
        (range (conjugateAxis (diagonal a * Q))) := by
      dsimp [Q]
      rw [← mul_assoc, range_conjugateAxis_quarterTurn, range_conjugateAxis_quarterTurn]
      exact h₁
    have h₂' : Disjoint (range axis) (range (conjugateAxis (Q * diagonal b * Q⁻¹))) := by
      dsimp only [Q]
      rw [quarterTurn_frameTranslation]
      exact disjoint_axis_inverse _ h₂
    have h := standard_width_sum_le_frame_distance_of_one_lt Q hQ a b ha hb h₁' h₂'
      (abs_trace_ge_two_of_signed_mem Γ _ (signed_mem_mul_inv Γ _ _ hA hB')) s (-t)
    simpa only [Q, conjugateAxis_quarterTurn, neg_neg] using h

theorem standard_frame_tubes_disjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ) (P : SL(2, ℝ))
    (hB : P * diagonal b * P⁻¹ ∈ Γ ∨ -(P * diagonal b * P⁻¹) ∈ Γ)
    (h₀ : Disjoint (range axis) (range (conjugateAxis P)))
    (h₁ : Disjoint (range (conjugateAxis P)) (range (conjugateAxis (diagonal a * P))))
    (h₂ : Disjoint (range axis) (range (conjugateAxis (P * diagonal b * P⁻¹)))) :
    Disjoint {z : ℍ | infDist z (range axis) < Real.arsinh (1 / Real.sinh (a / 2))}
      {z : ℍ | infDist z (range (conjugateAxis P)) < Real.arsinh (1 / Real.sinh (b / 2))} := by
  apply disjoint_infDist_tubes_of_separation _ _ (range_nonempty _) (range_nonempty _)
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact standard_width_sum_le_frame_distance Γ a b ha hb hA P hB h₀ h₁ h₂ s t

end WP.Geometry.HyperbolicCollar
