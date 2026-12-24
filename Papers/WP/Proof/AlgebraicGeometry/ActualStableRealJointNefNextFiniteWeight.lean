import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFactor

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct Filter
open scoped Topology

theorem finite_weight_rec (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (i : ℕ) (s : Finset ℕ) (hi : i ∉ s) (n : ℕ) :
    WP.realCoeff (finiteInverse a (insert i s)) (n + 1) =
      WP.realCoeff (finiteInverse a s) (n + 1) +
      (a i)⁻¹ * WP.realCoeff (finiteInverse a (insert i s)) n := by
  let F := finiteInverse a (insert i s)
  have hF := (finiteInverse_nonnegative a ha (insert i s)).1
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), factor (a i) z ≠ 0 :=
    (factor_analytic _).continuousAt.eventually_ne (by rw [factor_zero]; norm_num)
  have he : (fun z => factor (a i) z * F z) =ᶠ[𝓝 0] finiteInverse a s := by
    filter_upwards [hn] with z hz
    simp only [F, finiteInverse, Finset.prod_insert hi, inverseFactor, ← mul_assoc,
      mul_inv_cancel₀ hz, one_mul]
  have ht := taylor_congr he
  rw [taylor_mul (factor_analytic _) hF, factor_as_scaled,
    taylor_sub (g := fun z => ((a i)⁻¹ : ℝ) * (z : ℂ)) analyticAt_const
      (analyticAt_const.mul analyticAt_id), taylor_const,
    taylor_const_mul, taylor_id, sub_mul, mul_assoc] at ht
  have hc := congrArg (fun p : PowerSeries ℂ => (PowerSeries.coeff (n + 1) p).re) ht
  simp only [map_sub, PowerSeries.coeff_C_mul, one_mul, PowerSeries.coeff_succ_X_mul,
    taylor_coeff, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hc
  exact (sub_eq_iff_eq_add.mp hc)

theorem finite_weight_le (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (s : Finset ℕ) (n : ℕ) :
    WP.realCoeff (finiteInverse a s) (n + 1) ≤
      WP.realCoeff (finiteInverse a s) 1 * WP.realCoeff (finiteInverse a s) n := by
  induction s using Finset.induction_on with
  | empty =>
    have he : finiteInverse a ∅ = fun _ => 1 := by funext z; simp [finiteInverse]
    rw [he]
    simp [WP.realCoeff, ← taylor_coeff, taylor_const]
  | @insert i s hi ih =>
    have h₀ : WP.realCoeff (finiteInverse a (insert i s)) 0 = 1 := by
      simp [WP.realCoeff, WP.coeff, finiteInverse, inverseFactor, factor_zero]
    have hle : WP.realCoeff (finiteInverse a s) n ≤
        WP.realCoeff (finiteInverse a (insert i s)) n := by
      cases n with
      | zero => simp [WP.realCoeff, WP.coeff, finiteInverse, inverseFactor, factor_zero]
      | succ m =>
        rw [finite_weight_rec a ha i s hi m]
        exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (ha i).le)
          ((finiteInverse_nonnegative a ha _).2.2 _))
    rw [finite_weight_rec a ha i s hi n, finite_weight_rec a ha i s hi 0, h₀,
      mul_one, add_mul]
    exact add_le_add (ih.trans (mul_le_mul_of_nonneg_left hle
      ((finiteInverse_nonnegative a ha _).2.2 1))) le_rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
