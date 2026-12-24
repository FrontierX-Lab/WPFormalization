import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereVolumeLimit

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.SphereVolume
open Set Filter WP.Analysis
open scoped Topology

lemma sphere_shift_factor_relative_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |Real.rpow (((j : ℝ) + 1 + 3) / ((j : ℝ) + 1)) (7 / 2 : ℝ) /
          ((((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) *
           (((j : ℝ) + 1 + 2) / ((j : ℝ) + 1))) - 1| ≤ C / ((j : ℝ) + 1) := by
  let f : ℝ → ℝ := fun s => Real.rpow (1 + 3 * s) (7 / 2 : ℝ) /
    ((1 + s) * (1 + 2 * s))
  have hf : DifferentiableAt ℝ f 0 := by
    dsimp only [f]
    apply DifferentiableAt.div
    · apply DifferentiableAt.rpow_const
      · fun_prop
      · left; norm_num
    · fun_prop
    · norm_num
  have hf0 : f 0 = 1 := by simp [f]
  obtain ⟨C, hC, hc⟩ := hf.hasDerivAt.isBigO_sub.exists_pos
  have hi := WP.V5.Stage1.FixedGenusMarked.inverse_succ_tendsto_zero
  have ht := hc.bound.filter_mono hi
  simp only [hf0, sub_zero, Real.norm_eq_abs] at ht
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ht
  refine ⟨C, hC, J, fun j hj => ?_⟩
  have h := hJ j hj
  change |f (((j : ℝ) + 1)⁻¹) - 1| ≤ C * |((j : ℝ) + 1)⁻¹| at h
  have hp : 0 < (j : ℝ) + 1 := by positivity
  rw [abs_of_pos (inv_pos.mpr hp)] at h
  have he : Real.rpow (((j : ℝ) + 1 + 3) / ((j : ℝ) + 1)) (7 / 2 : ℝ) /
      ((((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) *
       (((j : ℝ) + 1 + 2) / ((j : ℝ) + 1))) = f (((j : ℝ) + 1)⁻¹) := by
    dsimp only [f]
    congr 2 <;> field_simp <;> ring
  rw [he]
  simpa only [div_eq_mul_inv] using h

end WP.V5.DenseGeometry.SphereVolume
