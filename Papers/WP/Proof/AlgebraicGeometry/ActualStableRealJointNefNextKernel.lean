import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFactor

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis

/-- The deflated product still contains a positive pole. -/
theorem weight_pos_interior (Y : ℝ) (hYi : Y ∈ Set.Ico 0 y₀) (n : ℕ) :
    0 < weight Y n := by
  have hY : Y ∈ Set.Icc 0 y₀ := ⟨hYi.1, hYi.2.le⟩
  obtain ⟨q, hm, hp, hf, _, _, hprod⟩ := kernel_zeros.2.2.2.2.2 Y hYi
  have hr := r_pos Y hYi
  have hr' : (r Y : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let A := fun j : ℕ => q (j + 1) / r Y
  have hA (j) : 0 < A j := div_pos (hp _) hr
  have hle (j) : A 0 ≤ A j :=
    div_le_div_of_nonneg_right (hm.monotone (by omega : 0 + 1 ≤ j + 1)) hr.le
  have hq := reciprocal_summable_of_positive_product q hp (fun z => K Y z / (a Y : ℂ)) hprod
  have hsum : Summable (fun j => (A j)⁻¹) := by
    convert (hq.comp_injective Nat.succ_injective).mul_left (r Y) using 1
    funext j
    simp only [A, inv_div, Function.comp_apply, Nat.succ_eq_add_one]
    ring
  rw [← weightGenerating_coeff Y hY n]
  refine inverse_product_pos (deflatedBarK Y) (deflatedBarK_differentiable Y)
    (deflatedBarK_zero Y hY) A (hA 0) hle hsum ?_ n
  intro w hw
  let F := fun j : ℕ => 1 - (r Y : ℂ) * w / (q j : ℂ)
  have he (j : ℕ) : F (j + 1) = 1 - w / (A j : ℂ) := by
    dsimp [F, A]
    push_cast
    field_simp
  have hM := positive_product_multipliable A hA hsum w
  have ht : HasProd (fun j : ℕ => F (j + 1)) (∏' j : ℕ, (1 - w / (A j : ℂ))) := by
    convert hM.hasProd using 1
    funext j
    exact he j
  have hall := HasProd.prod_range_mul (f := F) (k := 1) ht
  have hF : F 0 = 1 - w := by dsimp [F]; rw [hf]; field_simp
  rw [Finset.prod_range_one, hF] at hall
  have hk : HasProd F (barK Y w) := by
    simpa only [F, barK, hYi.2.ne, ite_false] using hprod ((r Y : ℂ) * w)
  have hw' : 1 - w ≠ 0 := by
    intro hz
    rw [← sub_eq_zero.mp hz, norm_one] at hw
    exact lt_irrefl _ hw
  have hlim := hM.hasProd
  have htail : (∏' j : ℕ, (1 - w / (A j : ℂ))) = deflatedBarK Y w :=
    mul_left_cancel₀ hw' ((hall.unique hk).trans (deflatedBarK_identity Y hY w).symm)
  rw [htail] at hlim
  exact hlim

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
