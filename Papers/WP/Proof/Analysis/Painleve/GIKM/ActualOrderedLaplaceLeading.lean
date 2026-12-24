import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedLaplaceGevrey

/-! Symbolic signed leading coefficient and the actual relative inverse-x
error. The actual nonzero CCH coefficient is never assigned a numerical value. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveCCHActual
open scoped Topology

def nativeStokesMultiplier : ℂ := (-2 * I) * (Real.sqrt Real.pi : ℂ) * actualCCHLocalS

lemma nativeStokesMultiplier_ne_zero : nativeStokesMultiplier ≠ 0 := by
  have hs : actualCCHLocalS ≠ 0 := actualCCHData_S_ne_zero
  have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp) hs

lemma actual_alpha_coefficient_zero :
    WP.coeff (fun z : ℂ => actualCCHLocalAlpha (1 + z)) 0 = 1 := by
  simpa only [WP.coeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, add_zero] using actualCCHLocal_spec.2.2.2.2.1

lemma actual_ordered_rescaled_leading (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x : ℝ, R ≤ x →
      ‖(Real.rpow x (1 / 2) : ℂ) * exp (x : ℂ) * orderedLaplaceJump φ x -
        nativeStokesMultiplier‖ ≤ C / x := by
  obtain ⟨C, B, R, hC, hB, hR, hgev⟩ := actual_ordered_rescaled_gevrey φ hφ hφπ
  refine ⟨C * B, R, mul_pos hC hB, hR, ?_⟩
  intro x hx
  have h := hgev 1 x hx
  have hlead : ((-2 * I) * actualCCHLocalS) *
      (∑ j ∈ Finset.range 1, (Real.Gamma ((1 / 2 : ℝ) + (j : ℝ)) / x ^ j) •
        WP.coeff (fun z : ℂ => actualCCHLocalAlpha (1 + z)) j) = nativeStokesMultiplier := by
    simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, pow_zero, div_one,
      actual_alpha_coefficient_zero, Complex.real_smul, mul_one, Real.Gamma_one_half_eq]
    unfold nativeStokesMultiplier
    ring
  simpa only [hlead, pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using h

lemma ordered_relative_error_identity (x : ℝ) (hx : 0 < x) (d : ℂ) :
    d / (nativeStokesMultiplier * exp (-(x : ℂ)) * (Real.rpow x (-1 / 2) : ℂ)) - 1 =
      ((Real.rpow x (1 / 2) : ℂ) * exp (x : ℂ) * d - nativeStokesMultiplier) /
        nativeStokesMultiplier := by
  have hp : (Real.rpow x (1 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  have hi : (Real.rpow x (-1 / 2) : ℂ) = (Real.rpow x (1 / 2) : ℂ)⁻¹ := by
    simp only [Real.rpow_eq_pow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx.le, Complex.ofReal_inv]
  rw [hi, Complex.exp_neg]
  field_simp [nativeStokesMultiplier_ne_zero, hp, Complex.exp_ne_zero]

/-- Exact signed symbolic leading estimate, at each allowed original angle. -/
theorem actual_ordered_leading_relative (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x : ℝ, R ≤ x →
      ‖orderedLaplaceJump φ x /
        (nativeStokesMultiplier * exp (-(x : ℂ)) * (Real.rpow x (-1 / 2) : ℂ)) - 1‖ ≤ C / x := by
  obtain ⟨C, R, hC, hR, hleading⟩ := actual_ordered_rescaled_leading φ hφ hφπ
  have hn : 0 < ‖nativeStokesMultiplier‖ := norm_pos_iff.mpr nativeStokesMultiplier_ne_zero
  refine ⟨C / ‖nativeStokesMultiplier‖, R, div_pos hC hn, hR, ?_⟩
  intro x hx
  rw [ordered_relative_error_identity x (hR.trans_le hx), norm_div]
  exact (div_le_div_of_nonneg_right (hleading x hx) hn.le).trans_eq (by ring)

end WP.Analysis.PainleveOrderedJumpActual
