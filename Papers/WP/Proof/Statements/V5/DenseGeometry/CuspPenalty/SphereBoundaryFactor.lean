import Papers.WP.Proof.Volumes.GrowingBoundaryMoments

noncomputable section
namespace WP.V5.DenseGeometry.SphereBoundary
open Set Filter

lemma relative_factor_quadratic (L : ℝ) :
    0 ≤ 1 - 1 / boundaryFactor 0 L ∧
    1 - 1 / boundaryFactor 0 L ≤ (1 / 16 : ℝ) * L ^ 2 := by
  have hb := boundaryLengthCoefficient_hasSum L
  have hm := boundary_length_quadratic_moment L
  have hbs : Summable (fun k : ℕ => boundaryLengthCoefficient L (k+1)) :=
    (summable_nat_add_iff 1).mpr hb.summable
  have hms : Summable (fun k : ℕ => ((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)+1)*
      boundaryLengthCoefficient L (k+1)) := (summable_nat_add_iff 1).mpr hm.1
  have he := hb.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, hb.tsum_eq] at he
  have hz : boundaryLengthCoefficient L 0 = 1 := by simp [boundaryLengthCoefficient]
  have he' : (∑' k : ℕ, boundaryLengthCoefficient L (k+1)) = boundaryFactor 0 L - 1 := by
    rw [hz] at he
    linarith
  have hme := hm.1.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,zero_add] at hme
  have htwo : 2 * (boundaryFactor 0 L - 1) ≤
      ∑' k : ℕ, (k:ℝ)*((k:ℝ)+1)*boundaryLengthCoefficient L k := by
    rw [← he', ← tsum_mul_left, ← hme]
    apply (hbs.mul_left 2).tsum_le_tsum _ hms
    intro k
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h : (2:ℝ) ≤ ((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)+1) := by push_cast; nlinarith
    exact mul_le_mul_of_nonneg_right h (boundaryLengthCoefficient_nonneg L (k+1))
  have hS := boundaryFactor_pos 0 L
  have hone := one_le_boundaryFactor 0 L
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hS).mpr (by simpa using hone))
  · have h : boundaryFactor 0 L - 1 ≤ ((1 / 16 : ℝ) * L ^ 2) * boundaryFactor 0 L := by
      nlinarith [hm.2]
    rw [show 1 - 1 / boundaryFactor 0 L = (boundaryFactor 0 L - 1) / boundaryFactor 0 L by
      field_simp]
    exact (div_le_iff₀ hS).mpr h

end WP.V5.DenseGeometry.SphereBoundary
