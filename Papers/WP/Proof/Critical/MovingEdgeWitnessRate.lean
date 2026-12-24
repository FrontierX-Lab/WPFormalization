import Mathlib

/-! The printed sublogarithmic witness error of (K.11) tends to zero
with its original enlarged radius R′ = R + width + 1. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.MovingEdgeWitnessFactors

open Filter
open scoped Topology

/-- The original analytic upper envelope of (K.11) is bounded eventually
by C*g^(-1/2+η) for every positive η. This uses the enlarging radius
from the cutoffs, including the transition width. -/
theorem moving_edge_witness_error_subpower
    (S R width : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (h₀ : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧ 0 ≤ width g)
    (hS : Tendsto (fun g => S g/Real.log (g:ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun g => R g/Real.log (g:ℝ)) atTop (𝓝 0))
    (hwidth : Tendsto (fun g => width g/Real.log (g:ℝ)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ g : ℕ in atTop,
      let R' := R g+width g+1
      C*Real.exp (C*(S g+R'+1))*(1+S g+R')^C*(g:ℝ)^(-(1/2:ℝ)) ≤
        C*(g:ℝ)^(-(1/2:ℝ)+η) := by
  intro η hη
  let w (g : ℕ) := S g+(R g+width g+1)
  have hconst : Tendsto (fun g : ℕ => (2:ℝ)/Real.log (g:ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2
  have hw : Tendsto (fun g => (w g+1)/Real.log (g:ℝ)) atTop (𝓝 0) := by
    convert (((hS.add hR).add hwidth).add hconst) using 1
    · funext g
      dsimp [w]
      ring
    · simp
  have hηcalc := hw.const_mul (2*C)
  rw [mul_zero] at hηcalc
  filter_upwards [h₀,eventually_ge_atTop (2:ℕ),hηcalc.eventually (eventually_lt_nhds hη)]
    with g hnon hg hsmall
  dsimp only
  have hw₀ : 0 ≤ w g := by simp only [w]; linarith [hnon.1,hnon.2.1,hnon.2.2]
  have hg₁ : (1:ℝ) < g := by exact_mod_cast (show 1<g by omega)
  have hg₀ : (0:ℝ) < g := zero_lt_one.trans hg₁
  have hlog := Real.log_pos hg₁
  have hsmall' : 2*C*(w g+1) ≤ η*Real.log (g:ℝ) := by
    change 2*C*((w g+1)/Real.log (g:ℝ)) < η at hsmall
    rw [←mul_div_assoc] at hsmall
    exact ((div_lt_iff₀ hlog).mp hsmall).le
  have hPoly : Real.log (1+w g) ≤ w g := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+w g by linarith)
    linarith
  have hW : Real.exp (C*(w g+1))*(1+w g)^C ≤ (g:ℝ)^η := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1+w g),←Real.exp_add,
      Real.rpow_def_of_pos hg₀]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hPoly hC.le
    nlinarith only [h,hsmall',hC]
  have hRewrite : 1+S g+(R g+width g+1) = 1+w g := by dsimp [w]; ring
  rw [hRewrite]
  change C*Real.exp (C*(w g+1))*(1+w g)^C*(g:ℝ)^(-(1/2:ℝ)) ≤ _
  calc
    _ = C*(Real.exp (C*(w g+1))*(1+w g)^C)*(g:ℝ)^(-(1/2:ℝ)) := by ring
    _ ≤ C*(g:ℝ)^η*(g:ℝ)^(-(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC.le) (Real.rpow_nonneg hg₀.le _)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hg₀,add_comm η]

/-- The explicit vanishing witness-error envelope used for the marked
conditional probability in (K.11). -/
theorem moving_edge_witness_error_tendsto_zero
    (S R width : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (h₀ : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧ 0 ≤ width g)
    (hS : Tendsto (fun g => S g/Real.log (g:ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun g => R g/Real.log (g:ℝ)) atTop (𝓝 0))
    (hwidth : Tendsto (fun g => width g/Real.log (g:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ =>
      let R' := R g+width g+1
      C*Real.exp (C*(S g+R'+1))*(1+S g+R')^C*(g:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
  have hLim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hLim
  apply squeeze_zero' ?_ ?_ hLim
  · filter_upwards [h₀] with g h
    dsimp only
    have hBase : 0 ≤ 1+S g+(R g+width g+1) := by linarith [h.1,h.2.1,h.2.2]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)
      (Real.rpow_nonneg hBase _)) (Real.rpow_nonneg (Nat.cast_nonneg g) _)
  · have h := moving_edge_witness_error_subpower S R width C hC h₀ hS hR hwidth
      (1/4) (by norm_num)
    simpa only [Function.comp_apply,show (-(1/2:ℝ)+1/4)= -(1/4) by norm_num] using h

end WP.V5.Stage1.MovingEdgeWitnessFactors
