import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourFiniteWedge
import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentNativePolynomial

/-! Actual fixed-order asymptotics of the single fundamental outer arc.
The angular frequencies are multiples of five, so all polynomial terms
integrate to zero without forming a new abstract five-sector interface. -/
noncomputable section
namespace WP.Analysis.PainleveContourActual
open Complex Set Filter MeasureTheory PainleveGIKMActual PainleveAdjacentActual
open WP.External.PainleveAnalytic
open WP.HigherOrder
open scoped Topology

lemma ray_nat_pow_polar (R θ : ℝ) (hR : 0 < R) (n : ℕ) :
    (ray θ R) ^ n = polarPower R θ (n : ℝ) := by
  have hp : polarPower R θ 1 = ray θ R := by simp [polarPower, ray]
  simpa only [hp, one_mul] using polarPower_nat_pow R θ 1 n hR

lemma fundamental_monomial_integral (R : ℝ) (m : ℕ) :
    (∫ θ : ℝ in contourAngle..0, (ray θ R) ^ (5 * m)) =
      if m = 0 then ((2 * Real.pi / 5 : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, zero_sub,
      Complex.real_smul, mul_one, ite_true, contourAngle]
    push_cast
    ring
  · rw [ite_eq_right hm]
    let c : ℂ := (5 * m : ℕ) * I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast Nat.mul_ne_zero (by omega : 5 ≠ 0) hm) I_ne_zero
    have he : Complex.exp (c * (contourAngle : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ)) using 1
      dsimp [c, contourAngle]
      congr 1
      push_cast
      ring
    have hf : (fun θ : ℝ => (ray θ R) ^ (5 * m)) =
        (fun θ : ℝ => (R : ℂ) ^ (5 * m) * Complex.exp (c * (θ : ℂ))) := by
      funext θ
      unfold ray
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2
      dsimp [c]
      push_cast
      ring
    rw [hf, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, he]
    simp

lemma arc_polynomial_monomial (g j : ℕ) (hg : 1 ≤ g) (hj : j ≤ g)
    (R θ : ℝ) (hR : 0 < R) :
    (ray θ R) ^ (5 * g - 1) *
      polarPower (R ^ 2) (2 * θ) (1 / 2 - 5 * (j : ℝ) / 2) =
        (ray θ R) ^ (5 * (g - j)) := by
  have hs : polarPower (R ^ 2) (2 * θ) (1 / 2 - 5 * (j : ℝ) / 2) =
      polarPower R θ (2 * (1 / 2 - 5 * (j : ℝ) / 2)) := by
    simpa only [Real.rpow_eq_pow, Real.rpow_two] using
      native_polar_comp R θ 2 (1 / 2 - 5 * (j : ℝ) / 2) hR
  rw [ray_nat_pow_polar R θ hR (5 * g - 1), hs, polarPower_mul R θ _ _ hR,
    ray_nat_pow_polar R θ hR (5 * (g - j))]
  congr 1
  simp only [Nat.cast_sub (by omega : 1 ≤ 5 * g), Nat.cast_mul,
    Nat.cast_one, Nat.cast_sub hj, Nat.cast_ofNat]
  ring

/-- The actual algebraic polynomial has exactly the coefficient residue
on a single 2pi/5 arc, with no order-uniform estimate assumed. -/
lemma original_polynomial_arc (g : ℕ) (hg : 1 ≤ g) (R : ℝ) (hR : 0 < R) :
    I * (∫ θ : ℝ in contourAngle..0, (ray θ R) ^ (5 * g - 1) *
      algebraicPolynomial zeroInstantonCoefficient g (R ^ 2) (2 * θ)) =
        (2 * (Real.pi : ℂ) * I / 5) * (zeroInstantonCoefficient g : ℂ) := by
  have hf : (fun θ : ℝ => (ray θ R) ^ (5 * g - 1) *
      algebraicPolynomial zeroInstantonCoefficient g (R ^ 2) (2 * θ)) =
      (fun θ : ℝ => ∑ j ∈ Finset.range (g + 1),
        (zeroInstantonCoefficient j : ℂ) * (ray θ R) ^ (5 * (g - j))) := by
    funext θ
    unfold algebraicPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjg : j ≤ g := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hm := arc_polynomial_monomial g j hg hjg R θ hR
    linear_combination (zeroInstantonCoefficient j : ℂ) * hm
  rw [hf, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, fundamental_monomial_integral]
    have he : (∑ j ∈ Finset.range (g + 1), (zeroInstantonCoefficient j : ℂ) *
        (if g - j = 0 then ((2 * Real.pi / 5 : ℝ) : ℂ) else 0)) =
          (zeroInstantonCoefficient g : ℂ) * ((2 * Real.pi / 5 : ℝ) : ℂ) := by
      have hs : (∑ j ∈ Finset.range (g + 1), (zeroInstantonCoefficient j : ℂ) *
          (if g - j = 0 then ((2 * Real.pi / 5 : ℝ) : ℂ) else 0)) =
          (zeroInstantonCoefficient g : ℂ) *
            (if g - g = 0 then ((2 * Real.pi / 5 : ℝ) : ℂ) else 0) := by
        apply Finset.sum_eq_single g
        · intro j hj hjg
          have hjle : j ≤ g := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hne : g - j ≠ 0 := by omega
          simp only [ite_eq_right hne, mul_zero]
        · intro hng
          exact (hng (by simp)).elim
      simpa only [Nat.sub_self, ite_true] using hs
    rw [he]
    push_cast
    ring
  · intro j _hj
    exact (by unfold ray; fun_prop : Continuous (fun θ : ℝ =>
      (zeroInstantonCoefficient j : ℂ) * (ray θ R) ^ (5 * (g - j)))).intervalIntegrable _ _

lemma coefficientArc_eq_angular (g : ℕ) (hg : 1 ≤ g) (R : ℝ) :
    coefficientArc g R = I * (∫ θ : ℝ in contourAngle..0,
      (ray θ R) ^ (5 * g - 1) * family 0 ((ray θ R) ^ 2)) := by
  unfold coefficientArc polarArcIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _hθ
  have hr : (R : ℂ) * exp ((θ : ℂ) * I) = ray θ R := by
    unfold ray
    rw [mul_comm (θ : ℂ) I]
  dsimp only
  rw [hr]
  unfold coefficientIntegrand
  rw [← mul_assoc, ← pow_succ']
  congr 2
  omega

lemma actual_arc_angular_continuous {R : ℝ} (hR : contourAnalyticRadius ≤ R) (g : ℕ) :
    ContinuousOn (fun θ : ℝ => (ray θ R) ^ (5 * g - 1) * family 0 ((ray θ R) ^ 2))
      (uIcc contourAngle 0) := by
  have hlo : contourAngle ≤ 0 := by unfold contourAngle; linarith [Real.pi_pos]
  rw [uIcc_of_le hlo]
  intro θ hθ
  have hA := contourAnalyticRadius_spec.2.1 R θ hR hθ
  have hc : ContinuousAt (fun η : ℝ => family 0 ((ray η R) ^ 2)) θ :=
    hA.continuousAt.comp (f := fun η : ℝ => (ray η R) ^ 2) (by unfold ray; fun_prop)
  exact ((by unfold ray; fun_prop : ContinuousAt
    (fun η : ℝ => (ray η R) ^ (5 * g - 1)) θ).mul hc).continuousWithinAt

lemma coefficientArc_error_identity (g : ℕ) (hg : 1 ≤ g) {R : ℝ}
    (hR : contourAnalyticRadius ≤ R) :
    coefficientArc g R - (2 * (Real.pi : ℂ) * I / 5) * (zeroInstantonCoefficient g : ℂ) =
      I * (∫ θ : ℝ in contourAngle..0, (ray θ R) ^ (5 * g - 1) *
        (family 0 (ray (2 * θ) (R ^ 2)) -
          algebraicPolynomial zeroInstantonCoefficient g (R ^ 2) (2 * θ))) := by
  have hRpos : 0 < R := (by linarith [contourAnalyticRadius_spec.1] :
    0 < contourAnalyticRadius).trans_le hR
  have hp : Continuous (fun θ : ℝ => (ray θ R) ^ (5 * g - 1) *
      algebraicPolynomial zeroInstantonCoefficient g (R ^ 2) (2 * θ)) := by
    unfold ray algebraicPolynomial polarPower
    fun_prop
  rw [coefficientArc_eq_angular g hg,
    ← original_polynomial_arc g hg R hRpos, ← mul_sub,
    ← intervalIntegral.integral_sub (actual_arc_angular_continuous hR g).intervalIntegrable
      (hp.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _hθ
  dsimp only
  rw [ray_square]
  ring

lemma arc_error_power (g : ℕ) (hg : 1 ≤ g) (R : ℝ) (hR : 0 < R) :
    R ^ (5 * g - 1) * Real.rpow (R ^ 2) (-(5 * (g : ℝ) + 4) / 2) =
      Real.rpow R (-5) := by
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_natCast R (5 * g - 1)]
  have hr : R ^ 2 = R ^ (2 : ℝ) := (Real.rpow_two R).symm
  rw [hr, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 5 * g)]
  push_cast
  ring

/-- Every fixed coefficient has the original outer-arc residue limit.
The actual large-radius threshold here may depend on g, as licensed. -/
theorem coefficientArc_tendsto (g : ℕ) (hg : 1 ≤ g) :
    Tendsto (coefficientArc g) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * I / 5) * (zeroInstantonCoefficient g : ℂ))) := by
  obtain ⟨C, R, hC, _hR, herror⟩ := family_fixed_algebraic 0 g (Real.pi / 5)
    (by positivity) (by linarith [Real.pi_pos])
  let T := max contourAnalyticRadius (max R 1)
  have hb : ∀ r : ℝ, T ≤ r →
      ‖coefficientArc g r - (2 * (Real.pi : ℂ) * I / 5) *
        (zeroInstantonCoefficient g : ℂ)‖ ≤ (2 * Real.pi / 5 * C) * Real.rpow r (-5) := by
    intro r hrt
    have hra : contourAnalyticRadius ≤ r := (le_max_left _ _).trans hrt
    have hr1 : 1 ≤ r := (le_max_right R 1).trans ((le_max_right _ _).trans hrt)
    have hrR : R ≤ r := (le_max_left R 1).trans ((le_max_right _ _).trans hrt)
    have hrpos : 0 < r := zero_lt_one.trans_le hr1
    have hsize : R ≤ r ^ 2 := by nlinarith
    have hi : ‖∫ θ : ℝ in contourAngle..0, (ray θ r) ^ (5 * g - 1) *
        (family 0 (ray (2 * θ) (r ^ 2)) -
          algebraicPolynomial zeroInstantonCoefficient g (r ^ 2) (2 * θ))‖ ≤
        (C * Real.rpow r (-5)) * |0 - contourAngle| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ hθ
      have hθ' := uIoc_subset_uIcc hθ
      rw [uIcc_of_le (show contourAngle ≤ 0 by unfold contourAngle; linarith [Real.pi_pos])]
        at hθ'
      have he := herror (r ^ 2) (2 * θ) hsize
        (by dsimp [contourAngle] at hθ'; norm_num; linarith [hθ'.1, Real.pi_pos])
        (by norm_num; linarith [hθ'.2, Real.pi_pos])
      have hn : ‖ray θ r‖ = r := by
        simp only [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
          Complex.norm_exp]
        simp
      rw [norm_mul, norm_pow, hn]
      calc
        _ ≤ r ^ (5 * g - 1) * (C * Real.rpow (r ^ 2) (-(5 * (g : ℝ) + 4) / 2)) :=
          mul_le_mul_of_nonneg_left he (pow_nonneg hrpos.le _)
        _ = C * Real.rpow r (-5) := by rw [mul_left_comm, arc_error_power g hg r hrpos]
    rw [coefficientArc_error_identity g hg hra, norm_mul, norm_I, one_mul]
    apply hi.trans_eq
    rw [abs_of_nonneg (show 0 ≤ 0 - contourAngle by
      unfold contourAngle; linarith [Real.pi_pos])]
    unfold contourAngle
    ring
  have hpow : Tendsto (fun r : ℝ => Real.rpow r (-5)) atTop (𝓝 0) := by
    simpa only [Real.rpow_eq_pow] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5)
  have hlim : Tendsto (fun r : ℝ => (2 * Real.pi / 5 * C) * Real.rpow r (-5))
      atTop (𝓝 0) := by simpa only [mul_zero] using hpow.const_mul (2 * Real.pi / 5 * C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop T] with r hr
  exact hb r hr

end WP.Analysis.PainleveContourActual
