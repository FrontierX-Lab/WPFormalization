import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The subpolynomial area of the original moving cutoff and the resulting
global constant error at the (c^2) spectral scale. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics
open Real Filter Asymptotics WP.V5.Task2.CriticalMoving
open scoped Topology

/-- The deterministic waist cap after the finite-bin comparison in Appendix K. -/
def movingWaistCap (g : ℕ) (c : ℝ) : ℝ :=
  4 * log (1/c) + log (c * log g)

/-- The deterministic support upper bound appearing just after (K.17). -/
def movingSupportAreaBound (g : ℕ) (c : ℝ) : ℝ :=
  2*Real.pi + movingWaistCap g c * sinh (edgeGoodRadius g c)

private theorem moving_scale_bounds (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g) * log g) atTop atTop) :
    ∀ᶠ g in atTop, 1 < g ∧ 0 < cuspScale g (n g) ∧ 1 / cuspScale g (n g) ≤ log g ∧
      0 ≤ movingWaistCap g (cuspScale g (n g)) ∧
      movingWaistCap g (cuspScale g (n g)) ≤ 5 * log g ∧
      0 ≤ movingSupportAreaBound g (cuspScale g (n g)) := by
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with g hg hx hc1
  let c := cuspScale g (n g)
  have hGr : (1 : ℝ) < g := by exact_mod_cast hg
  have hL : 0 < log (g : ℝ) := log_pos hGr
  have hc0 : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hx) hL.le
  have hinv : 1 / c ≤ log g := (div_le_iff₀ hc0).mpr (by simpa only [mul_comm] using hx)
  have hLinv₀ : 0 < 1 / c := one_div_pos.mpr hc0
  have hLlog : log (log (g : ℝ)) ≤ log g := (log_le_sub_one_of_pos hL).trans (by linarith)
  have hFirst : log (1 / c) ≤ log g := (log_le_log hLinv₀ hinv).trans hLlog
  have hSecond : log (c * log g) ≤ log g := (log_le_log
    (mul_pos hc0 hL) (mul_le_of_le_one_left hL.le hc1.le)).trans hLlog
  have hCap0 : 0 ≤ movingWaistCap g c := by
    unfold movingWaistCap
    exact add_nonneg (mul_nonneg (by norm_num)
      (log_nonneg ((le_div_iff₀ hc0).mpr (by simpa only [one_mul] using hc1.le))))
      (log_nonneg hx)
  have hCap : movingWaistCap g c ≤ 5 * log g := by
    unfold movingWaistCap
    linarith
  have hRadius : 0 ≤ edgeGoodRadius g c := by
    unfold edgeGoodRadius edgeRadius edgeTransition
    positivity
  have hSinh : 0 ≤ sinh (edgeGoodRadius g c) := Real.sinh_nonneg_iff.mpr hRadius
  exact ⟨hg,hc0,hinv,hCap0,hCap,add_nonneg (by positivity) (mul_nonneg hCap0 hSinh)⟩

/-- For every positive exponent the exact deterministic support bound in K.17
is eventually bounded by that power of the original genus. -/
theorem moving_support_area_subpolynomial (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g) * log g) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, movingSupportAreaBound g (cuspScale g (n g)) ≤ (g : ℝ)^ε := by
  have hδ : 0 < ε/4 := by positivity
  have hPow : Tendsto (fun g : ℕ => (g : ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp tendsto_natCast_atTop_atTop
  have hCast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogSmall := hCast.eventually ((isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1/5))
  have hRad := (edge_radius_numerical_proved n hc hlog).1.eventually (gt_mem_nhds hδ)
  filter_upwards [moving_scale_bounds n hc hlog, hPow.eventually_ge_atTop (2*Real.pi),
    hPow.eventually_ge_atTop 2, hLogSmall, hRad] with g hg hπ hTwo hLog hRad
  let c := cuspScale g (n g)
  let R := edgeGoodRadius g c
  have hGr : (1 : ℝ) < g := by exact_mod_cast hg.1
  have hG0 : (0 : ℝ) < g := zero_lt_one.trans hGr
  have hL : 0 < log (g : ℝ) := log_pos hGr
  have hLBound : 5 * log (g : ℝ) ≤ (g : ℝ)^(ε/4) := by
    have h := hLog
    change ‖log (g : ℝ)‖ ≤ (1/5 : ℝ) * ‖(g : ℝ)^(ε/4)‖ at h
    rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (rpow_nonneg hG0.le _)] at h
    linarith
  have hExp : exp R ≤ (g : ℝ)^(ε/4) := by
    rw [rpow_def_of_pos hG0]
    apply exp_le_exp.mpr
    have hb := (div_lt_iff₀ hL).mp hRad
    change R < _ at hb
    linarith
  have hSinh : sinh R ≤ exp R := by
    rw [Real.sinh_eq]
    linarith [exp_pos R, exp_pos (-R)]
  have hProd : movingWaistCap g c * sinh R ≤ (g : ℝ)^(ε/2) := by
    calc
      _ ≤ movingWaistCap g c * exp R := mul_le_mul_of_nonneg_left hSinh hg.2.2.2.1
      _ ≤ (g : ℝ)^(ε/4) * (g : ℝ)^(ε/4) :=
        mul_le_mul ((hg.2.2.2.2.1).trans hLBound) hExp (exp_pos _).le (rpow_nonneg hG0.le _)
      _ = _ := by rw [← rpow_add hG0,show ε/4+ε/4=ε/2 by ring]
  change 2*Real.pi + movingWaistCap g c * sinh R ≤ (g : ℝ)^ε
  calc
    _ ≤ 2 * (g : ℝ)^(ε/2) := by linarith
    _ ≤ (g : ℝ)^(ε/2) * (g : ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hTwo (rpow_nonneg hG0.le _)
    _ = _ := by rw [← rpow_add hG0,show ε/2+ε/2=ε by ring]

/-- K.17's support-area fraction contributes negligible constant-mode
projection error compared with the original spectral observation scale. -/
theorem moving_centering_area_error_tendsto_zero (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g) * log g) atTop atTop) :
    Tendsto (fun g => sqrt (movingSupportAreaBound g (cuspScale g (n g)) /
        (2*Real.pi*(2*(g : ℝ)+(n g : ℝ)-2))) / (cuspScale g (n g))^2)
      atTop (𝓝 0) := by
  have hCast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLn := hCast.eventually ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/16 by norm_num)).def one_pos)
  refine squeeze_zero' (Eventually.of_forall (fun g => div_nonneg (sqrt_nonneg _) (sq_nonneg _))) ?_
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/8 by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [moving_scale_bounds n hc hlog, hLn,
    moving_support_area_subpolynomial n hc hlog (1/2) (by norm_num)] with g hg hLn hArea
  let c := cuspScale g (n g)
  let A := 2*Real.pi*(2*(g : ℝ)+(n g : ℝ)-2)
  let B := movingSupportAreaBound g c
  have hG1 : (1 : ℝ) < g := by exact_mod_cast hg.1
  have hG0 : (0 : ℝ) < g := zero_lt_one.trans hG1
  have hGn : (2 : ℝ) ≤ g := by exact_mod_cast (show 2 ≤ g by omega)
  have hA : (g : ℝ) ≤ A := by
    have hAux : (g : ℝ) ≤ 2*(g : ℝ)+(n g : ℝ)-2 := by linarith [Nat.cast_nonneg (α := ℝ) (n g)]
    calc
      _ ≤ 2*(g : ℝ)+(n g : ℝ)-2 := hAux
      _ ≤ A := le_mul_of_one_le_left (hG0.le.trans hAux) (by linarith [pi_gt_three])
  have hB : 0 ≤ B := hg.2.2.2.2.2
  have hFraction : B / A ≤ (g : ℝ)^(-(1/2 : ℝ)) := by
    calc
      _ ≤ (g : ℝ)^(1/2 : ℝ) / A := div_le_div_of_nonneg_right hArea (hG0.le.trans hA)
      _ ≤ (g : ℝ)^(1/2 : ℝ) / g :=
        div_le_div_of_nonneg_left (rpow_nonneg hG0.le _) hG0 hA
      _ = _ := by
        rw [div_eq_mul_inv, show (g : ℝ)⁻¹ = (g : ℝ)^(-1 : ℝ) by
          rw [rpow_neg hG0.le,rpow_one], ← rpow_add hG0]
        norm_num
  have hSqrt : sqrt (B / A) ≤ (g : ℝ)^(-(1/4 : ℝ)) := by
    apply (sqrt_le_sqrt hFraction).trans_eq
    rw [sqrt_eq_rpow, ← rpow_mul hG0.le]
    norm_num
  have hLog : log (g : ℝ) ≤ (g : ℝ)^(1/16 : ℝ) := by
    have hh := hLn
    change ‖log (g : ℝ)‖ ≤ (1 : ℝ)*‖(g : ℝ)^(1/16 : ℝ)‖ at hh
    simpa only [one_mul,Real.norm_of_nonneg (log_pos hG1).le,
      Real.norm_of_nonneg (rpow_nonneg hG0.le _)] using hh
  have hInvLog : c⁻¹ ≤ log g := by simpa only [one_div] using hg.2.2.1
  have hInv : c⁻¹ ≤ (g : ℝ)^(1/16 : ℝ) := hInvLog.trans hLog
  have hNN : 0 ≤ c⁻¹ := inv_nonneg.mpr hg.2.1.le
  change sqrt (B/A) / c^2 ≤ (g : ℝ)^(-(1/8 : ℝ))
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (g : ℝ)^(-(1/4 : ℝ)) * ((g : ℝ)^(1/16 : ℝ))^2 :=
      mul_le_mul hSqrt (pow_le_pow_left₀ hNN hInv 2) (sq_nonneg _) (rpow_nonneg hG0.le _)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG0.le, ← Real.rpow_add hG0]
      norm_num

end WP.V5.Stage1.CriticalMovingNumerics
