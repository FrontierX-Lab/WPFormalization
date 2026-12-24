import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevLax
import Papers.WP.Proof.Analysis.Painleve.GIKMBaseAlgebraic

/-! The original wide-sector Painlevé branch on the negative deformation
ray approaches the positive double-turning profile at the exact rate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Filter Set
open PainleveGIKMActual WP.External.PainleveAnalytic WP.HigherOrder
open scoped Topology

private def kapaevRadius : ℝ := Real.rpow 6 (-1 / 5 : ℝ)

private lemma kapaevRadius_pos : 0 < kapaevRadius := by
  unfold kapaevRadius
  exact Real.rpow_pos_of_pos (by norm_num) _

private lemma kapaevRadius_fifth : kapaevRadius ^ 5 = 1 / 6 := by
  have hnorm : ‖kapaevScale‖ = kapaevRadius := by
    unfold kapaevScale
    rw [norm_mul, norm_exp]
    have he : (I * ((Real.pi / 5 : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [he, Real.exp_zero, mul_one, norm_real, Real.norm_eq_abs]
    change |kapaevRadius| = kapaevRadius
    exact abs_of_pos kapaevRadius_pos
  have h := congrArg norm kapaevScale_fifth
  rw [norm_pow, hnorm] at h
  norm_num at h ⊢
  exact h

lemma negativeKapaev_scaled_parameter (a : ℝ) :
    kapaevScale * (-6 * (a : ℂ) ^ 2) =
      ray (-4 * Real.pi / 5) (6 * kapaevRadius * a ^ 2) := by
  have h : exp (I * ((-4 * Real.pi / 5 : ℝ) : ℂ)) =
      -exp (I * ((Real.pi / 5 : ℝ) : ℂ)) := by
    rw [show I * ((-4 * Real.pi / 5 : ℝ) : ℂ) =
        I * ((Real.pi / 5 : ℝ) : ℂ) - (Real.pi : ℂ) * I by push_cast; ring,
      exp_sub, exp_pi_mul_I]
    ring
  rw [ray, h]
  unfold kapaevScale kapaevRadius
  push_cast
  ring

private lemma negativeKapaev_leading_term {a : ℝ} (ha : 0 ≤ a) :
    kapaevScale ^ 2 *
      algebraicPolynomial zeroInstantonCoefficient 0 (6 * kapaevRadius * a ^ 2)
        (-4 * Real.pi / 5) = (a : ℂ) := by
  have hR : 0 ≤ 6 * kapaevRadius := mul_nonneg (by norm_num) kapaevRadius_pos.le
  have hnorm : kapaevRadius ^ 2 * Real.sqrt (6 * kapaevRadius) = 1 := by
    have hs : (kapaevRadius ^ 2 * Real.sqrt (6 * kapaevRadius)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR]
      linear_combination 6 * kapaevRadius_fifth
    exact (sq_eq_sq₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mp hs
  have hr : (6 * kapaevRadius * a ^ 2) ^ (1 / 2 : ℝ) =
      Real.sqrt (6 * kapaevRadius) * a := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hR, Real.sqrt_sq ha]
  have hpi :
      exp (I * ((Real.pi / 5 : ℝ) : ℂ)) ^ 2 *
          exp (I * (((1 / 2 : ℝ) * (-4 * Real.pi / 5) : ℝ) : ℂ)) = 1 := by
    rw [← exp_nat_mul, ← exp_add]
    have hh : (2 : ℂ) * (I * ((Real.pi / 5 : ℝ) : ℂ)) +
        I * (((1 / 2 : ℝ) * (-4 * Real.pi / 5) : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    change exp ((2 : ℂ) * _ + _) = _
    rw [hh, exp_zero]
  norm_num [algebraicPolynomial, polarPower] at ⊢
  have hc : I * (1 / 2 * (-(4 * (Real.pi : ℂ)) / 5)) =
      I * (((1 / 2 : ℝ) * (-4 * Real.pi / 5) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hr, hc]
  change (((kapaevRadius : ℂ) * exp (I * ((Real.pi / 5 : ℝ) : ℂ))) ^ 2) *
    (((Real.sqrt (6 * kapaevRadius) * a : ℝ) : ℂ) *
      exp (I * (((1 / 2 : ℝ) * (-4 * Real.pi / 5) : ℝ) : ℂ))) = _
  rw [ofReal_mul]
  calc
    _ = (((kapaevRadius : ℂ) ^ 2) * (Real.sqrt (6 * kapaevRadius) : ℂ)) *
      (a : ℂ) * (exp (I * ((Real.pi / 5 : ℝ) : ℂ)) ^ 2 *
        exp (I * (((1 / 2 : ℝ) * (-4 * Real.pi / 5) : ℝ) : ℂ))) := by ring
    _ = _ := by
      rw [hpi, mul_one]
      exact_mod_cast (congrArg (fun b : ℝ => b * a) hnorm).trans (one_mul a)

/-- The same original analytic branch is regular on the eventual negative
deformation ray, and its deviation from the positive saddle profile is
controlled by the original fixed-order algebraic estimate. -/
theorem actualKapaevY_negative_ray_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop,
      (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0 ∧
      ‖actualKapaevY 0 (-6 * (a : ℂ) ^ 2) - (a : ℂ)‖ ≤
        C * (6 * kapaevRadius * a ^ 2) ^ (-2 : ℝ) := by
  let δ := Real.pi / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ < 4 * Real.pi / 5 := by dsimp [δ]; linarith [Real.pi_pos]
  obtain ⟨D, R, hD, _, hAlg⟩ := baseSolution_fixed_algebraic_zero δ hδ hδ'
  obtain ⟨S, _, hAn⟩ := baseSolution_sector_analytic δ hδ hδ'
  have hnorm : 0 < ‖kapaevScale ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero _ kapaevScale_ne_zero)
  refine ⟨‖kapaevScale ^ 2‖ * D, mul_pos hnorm hD, ?_⟩
  have hT : Tendsto (fun a : ℝ => 6 * kapaevRadius * a ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop
      (mul_pos (by norm_num) kapaevRadius_pos)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT.eventually (eventually_ge_atTop R),
    hT.eventually (eventually_gt_atTop S)] with a ha hR hS
  constructor
  · change AnalyticAt ℂ (family 0) (kapaevScale * (-6 * (a : ℂ) ^ 2))
    rw [family_zero, negativeKapaev_scaled_parameter]
    apply hAn
    refine ⟨6 * kapaevRadius * a ^ 2,-4 * Real.pi / 5,hS,?_,?_,rfl⟩
    · norm_num
      dsimp [δ]
      linarith [Real.pi_pos]
    · norm_num
      dsimp [δ]
      linarith [Real.pi_pos]
  · rw [actualKapaevY, family_zero, negativeKapaev_scaled_parameter,
      ← negativeKapaev_leading_term ha.le, ← mul_sub, norm_mul, mul_assoc]
    have hb := hAlg (6 * kapaevRadius * a ^ 2) (-4 * Real.pi / 5) hR
      (by dsimp [δ]; linarith [Real.pi_pos]) (by dsimp [δ]; linarith [Real.pi_pos])
    norm_num [neg_mul] at hb ⊢
    rw [← norm_pow]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (norm_nonneg (kapaevScale ^ 2))

end WP.Analysis.PainleveKapaevActual
