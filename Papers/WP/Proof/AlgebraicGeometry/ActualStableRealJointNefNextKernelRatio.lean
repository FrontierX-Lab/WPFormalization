import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextConvolution
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiniteWeight

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct Filter
open scoped Topology

theorem inverse_product_ratio (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf₀ : f 0 = 1)
    (a : ℕ → ℝ) (ha₀ : 0 < a 0) (ha : ∀ i, a 0 ≤ a i)
    (hSum : Summable (fun i : ℕ => (a i)⁻¹))
    (hProd : ∀ z : ℂ, ‖z‖ < 1 → HasProd (fun i : ℕ => 1 - z / (a i : ℂ)) (f z))
    (n : ℕ) :
    WP.realCoeff (fun z => (f z)⁻¹) (n + 1) ≤
      WP.realCoeff (fun z => (f z)⁻¹) 1 * WP.realCoeff (fun z => (f z)⁻¹) n := by
  have hai (i) : 0 < a i := ha₀.trans_le (ha i)
  have hSum' : Summable (fun i : ℕ => 1 / a i) := by simpa only [one_div] using hSum
  obtain ⟨δ, hδ, _, hδa, hNZ, hU⟩ :=
    locally_uniform_inverse_product f a (a 0) 1 ha₀ zero_lt_one ha hSum' hProd
  have ht (j : ℕ) : Tendsto (fun s : Finset ℕ => WP.realCoeff (finiteInverse a s) j) atTop
      (𝓝 (WP.realCoeff (fun z => (f z)⁻¹) j)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (coefficients_tendsto_inverse f hf (by rw [hf₀]; exact one_ne_zero)
        a hai δ hδ hδa hNZ hU j)
  exact le_of_tendsto_of_tendsto (ht (n + 1)) ((ht 1).mul (ht n))
    (Eventually.of_forall fun s => finite_weight_le a hai s n)

theorem weight_ratio (Y : ℝ) (hYi : Y ∈ Set.Ico 0 y₀) (n : ℕ) :
    weight Y (n + 1) ≤ weight Y 1 * weight Y n := by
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
  simp only [← weightGenerating_coeff Y hY]
  refine inverse_product_ratio (deflatedBarK Y) (deflatedBarK_differentiable Y)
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

theorem weight_step_zero (n : ℕ) : weight 0 (n + 1) ≤ weight 0 n := by
  have h₀ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos⟩
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hX : (iteratedDeriv 2 X 0).re = -1 := by
    rw [iteratedDeriv_X_zero_re 2 (by norm_num)]
    norm_num
  have h₁ : weight 0 1 ≤ 1 := by
    simp only [weight, theta_one 0 h₀, Complex.ofReal_zero, hX, a_zero, r_zero_parameter,
      one_ne_zero, ite_false, Nat.sub_self, theta_zero_closed 0 hc]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  exact (weight_ratio 0 h₀ n).trans (mul_le_of_le_one_left (weight_nonneg 0 hc _) h₁)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
