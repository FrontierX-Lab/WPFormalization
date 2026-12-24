import Papers.WP.Proof.External.BCSingularInverseCompositionScope
import Papers.WP.Proof.Analysis.CircleCoefficientLocalization
import Papers.WP.Proof.Analysis.GaussianSaddleIntegral
import Papers.WP.Proof.Analysis.AnalyticLagrangeBurmann
import Papers.WP.Proof.Analysis.AnalyticInversePhase

/-! Ordinary analytic inverse composition, independently reviewed by Root.
Primary: Flajolet--Sedgewick, Analytic Combinatorics (2009), author PDF
https://algo.inria.fr/flajolet/Publications/book.pdf : H1 (35) printed402,
H2 (36) printed403, Theorem VI.6/proof printed404--406; composition followed
by VI.1 printed381 and VI.3/Corollary VI.1 printed390--392. Subtract analytic
constant/integer-power terms before square-root coefficient transfer.

Review receipt: _out/v5-task2/root-source-review/singular-inverse-composition.md.
The exact candidate SHA is 734c69843e100a41f99692e014bb81fce3af537e170be767237c0e7dd637e48c.
All actual BC analytic hypotheses, germ/cell identification, constants and size
bounds remain separate OWN obligations. No uniform-angle or endpoint relative
conclusion is part of this ordinary theorem. -/


noncomputable section

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.CoefficientRoot
open WP.Analysis

private theorem coeff_derivative (f : ℂ → ℂ) (n : ℕ) :
    WP.coeff (deriv f) n = (n.succ : ℂ) * WP.coeff f n.succ := by
  simpa only [taylor_coeff, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm] using
    congrArg (PowerSeries.coeff n) (taylor_deriv (f := f))

private theorem normalization_eq {τ b d : ℝ} (hτ : 0 < τ) (hb : 0 < b) (hd : 0 < d) :
    (2 * Real.pi) * (Real.sqrt (2 * b / d) / (2 * Real.sqrt Real.pi)) =
      τ * Real.sqrt (2 * Real.pi / (τ ^ 2 * d / b)) := by
  have hs := Real.sq_sqrt (show 0 ≤ 2 * b / d by positivity)
  have hp := Real.sq_sqrt Real.pi_pos.le
  have hRight := Real.sq_sqrt (show 0 ≤ 2 * Real.pi / (τ ^ 2 * d / b) by positivity)
  have hLeft :
      ((2 * Real.pi) * (Real.sqrt (2 * b / d) / (2 * Real.sqrt Real.pi))) ^ 2 =
        2 * Real.pi * b / d := by
    rw [mul_pow, div_pow, mul_pow, mul_pow, hs, hp]
    field_simp [Real.pi_ne_zero, hd.ne']
  have hRight' : (τ * Real.sqrt (2 * Real.pi / (τ ^ 2 * d / b))) ^ 2 =
      2 * Real.pi * b / d := by
    rw [mul_pow, hRight]
    field_simp [hτ.ne', hd.ne', hb.ne']
  have he := (sq_eq_sq_iff_abs_eq_abs _ _).1 (hLeft.trans hRight'.symm)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at he
  exact he

private theorem negative_three_halves_mul {x : ℝ} (hx : 0 < x) :
    x ^ (-3 / 2 : ℝ) * (x * Real.sqrt x) = 1 := by
  have hOne : x * Real.sqrt x = x ^ (1 + 1 / 2 : ℝ) := by
    rw [Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hOne, ← Real.rpow_add hx, show (-3 / 2 : ℝ) + (1 + 1 / 2) = 0 by norm_num,
    Real.rpow_zero]

namespace Classical

/-- The normalized coefficient at each positive index as a single Gaussian saddle.
The phase and the amplitude both extend holomorphically around zero. -/
theorem inverse_composition_saddle {φ Y : ℂ → ℂ} {r τ : ℝ} (hτ : 0 < τ) (hτr : τ < r)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 r))
    (hCoeffs : ∀ n : ℕ, (WP.coeff φ n).im = 0 ∧ 0 ≤ (WP.coeff φ n).re)
    (h0 : 0 < (WP.coeff φ 0).re) (h1 : 0 < (WP.coeff φ 1).re)
    (hCritical : φ (τ : ℂ) = (τ : ℂ) * deriv φ τ)
    (hb : 0 < (φ (τ : ℂ)).re) (hd : 0 < (iteratedDeriv 2 φ (τ : ℂ)).re)
    (hY : AnalyticAt ℂ Y 0) (hY0 : Y 0 = 0)
    (hYEq : ∀ᶠ z : ℂ in 𝓝 0, Y z = z * φ (Y z))
    {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ) (hψd : deriv ψ (τ : ℂ) ≠ 0) :
    let b := (φ (τ : ℂ)).re
    let d := (iteratedDeriv 2 φ (τ : ℂ)).re
    let D := Real.sqrt (2 * b / d) / (2 * Real.sqrt Real.pi)
    ∃ (q a : ℝ → ℂ) (B β v : ℝ) (R A : ℂ → ℂ) (K : ℂ),
      Continuous q ∧ Continuous a ∧ 0 < β ∧ 0 < v ∧ 0 ≤ B ∧
      (∀ t ∈ Icc (-Real.pi) Real.pi, ‖a t‖ ≤ B) ∧
      (∀ t ∈ Icc (-Real.pi) Real.pi, ‖q t‖ ≤ Real.exp (-β * t ^ 2)) ∧
      AnalyticAt ℂ R 0 ∧ R 0 = -(v : ℂ) / 2 ∧
      (∀ᶠ t : ℝ in 𝓝 0, q t = Complex.exp ((t : ℂ) ^ 2 * R t)) ∧
      AnalyticAt ℂ A 0 ∧ (∀ t : ℝ, a t = A t) ∧
      K * (a 0 * (Real.sqrt (2 * Real.pi / v) : ℂ)) = 1 ∧
      ∀ n : ℕ, K * ((Real.sqrt (n.succ : ℝ) : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ) =
          ((τ / b : ℝ) : ℂ) ^ n.succ * WP.coeff (ψ ∘ Y) n.succ /
            (deriv ψ (τ : ℂ) * (D : ℂ) * (((n.succ : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) := by
  let b := (φ (τ : ℂ)).re
  let d := (iteratedDeriv 2 φ (τ : ℂ)).re
  let v := τ ^ 2 * d / b
  let C := deriv ψ (τ : ℂ)
  let D := Real.sqrt (2 * b / d) / (2 * Real.sqrt Real.pi)
  have hDP : 0 < D := by dsimp [D]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDP.ne'
  have hPiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : 2 * Real.pi ≠ 0)
  have hψAnalytic (z : ℂ) : AnalyticAt ℂ ψ z := hψ.analyticAt z
  have h0mem : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self (hτ.trans hτr)
  have hφ0 : φ 0 ≠ 0 := by
    intro h
    rw [show WP.coeff φ 0 = φ 0 by simp [WP.coeff], h] at h0
    exact (lt_irrefl 0) h0
  have htmem : (τ : ℂ) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hτ.le] using hτr
  have hRealValue : φ (τ : ℂ) = (b : ℂ) :=
    analytic_real_coeff_value hφ (by simpa only [abs_of_pos hτ] using hτr)
      (fun k => (hCoeffs k).1)
  have hD2 (z : ℂ) : iteratedDeriv 2 φ z = deriv (deriv φ) z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hDerivTwo : iteratedDeriv 2 φ = deriv (deriv φ) := funext hD2
  have hRealD : iteratedDeriv 2 φ (τ : ℂ) = (d : ℂ) := by
    apply analytic_real_coeff_value
    · intro z hz
      rw [hDerivTwo]
      exact (hφ z hz).deriv.deriv
    · simpa only [abs_of_pos hτ] using hτr
    · intro k
      rw [hDerivTwo, coeff_derivative, coeff_derivative]
      simp only [Complex.mul_im, Complex.natCast_im, zero_mul, add_zero, (hCoeffs _).1,
        mul_zero]
  have hVariance : (τ : ℂ) ^ 2 * iteratedDeriv 2 φ τ / (b : ℂ) = (v : ℂ) := by
    rw [hRealD]
    push_cast [v]
    rfl
  let z : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  let q : ℝ → ℂ := fun t => φ ((τ : ℂ) * z t) / ((b : ℂ) * z t)
  let a : ℝ → ℂ := fun t => z t * deriv ψ ((τ : ℂ) * z t)
  have hz : Continuous z := by dsimp only [z]; fun_prop
  have hza : Continuous (fun t => (τ : ℂ) * z t) := continuous_const.mul hz
  have hznorm (t : ℝ) : ‖z t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzball (t : ℝ) : (τ : ℂ) * z t ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_of_nonneg hτ.le,
      hznorm, mul_one] using hτr
  have hφOn : ContinuousOn φ (Metric.ball 0 r) := hφ.continuousOn
  have hφZ : Continuous (fun t => φ ((τ : ℂ) * z t)) :=
    continuousOn_univ.mp (hφOn.comp hza.continuousOn (fun t _ => hzball t))
  have hq : Continuous q := hφZ.div (continuous_const.mul hz)
    (fun t => mul_ne_zero hbC (Complex.exp_ne_zero _))
  have ha : Continuous a := hz.mul
    ((continuous_iff_continuousAt.2 fun u => (hψAnalytic u).deriv.continuousAt).comp hza)
  have ha0 : a 0 = C := by simp [a, z, C]
  let E : ℂ → ℂ := fun u => Complex.exp (u * Complex.I)
  let A : ℂ → ℂ := fun u => E u * deriv ψ ((τ : ℂ) * E u)
  have hE : AnalyticAt ℂ E 0 := (analyticAt_id.mul analyticAt_const).cexp
  have hA : AnalyticAt ℂ A 0 :=
    hE.mul ((hψAnalytic _).deriv.comp (analyticAt_const.mul hE))
  obtain ⟨R, hR, hR0, hExp⟩ := inverse_critical_phase_analytic
    (hφ _ htmem) hb.ne' hRealValue hCritical hVariance
  have hRc : ContinuousAt (fun t : ℝ => R (t : ℂ)) 0 := by
    have hu : ContinuousAt R ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero] using hR.continuousAt
    exact hu.comp Complex.continuous_ofReal.continuousAt
  have hRz : R ((0 : ℝ) : ℂ) = -(v : ℂ) / 2 := by
    simpa only [Complex.ofReal_zero] using hR0
  obtain ⟨β, hβ, hDom⟩ := saddle_global_gaussian_bound hq hv hRc hRz hExp
    (fun t ht htne => inverse_phase_norm_lt_one hφ hτ hτr hb hRealValue hCoeffs h0 h1 ht htne)
  have hDomNonempty : (Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, by simp [Real.pi_pos.le]⟩
  obtain ⟨tMax, htMax, hMax⟩ :=
    isCompact_Icc.exists_isMaxOn hDomNonempty ha.norm.continuousOn
  let B := ‖a tMax‖
  have hB : 0 ≤ B := norm_nonneg _
  have hAmp (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) : ‖a t‖ ≤ B :=
    (isMaxOn_iff.mp hMax) t ht
  have hNormalized : ((2 * Real.pi : ℝ) : ℂ) * (D : ℂ) =
      (τ : ℂ) * (Real.sqrt (2 * Real.pi / v) : ℂ) := by
    exact_mod_cast normalization_eq hτ hb hd
  let ratio : ℕ → ℂ := fun n =>
    ((τ / b : ℝ) : ℂ) ^ n * WP.coeff (ψ ∘ Y) n /
      (C * (D : ℂ) * (((n : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ))
  let K := (τ : ℂ) / (((2 * Real.pi : ℝ) : ℂ) * (C * (D : ℂ)))
  have hLimit : K * (C * (Real.sqrt (2 * Real.pi / v) : ℂ)) = 1 := by
    dsimp only [K]
    rw [div_mul_eq_mul_div]
    apply (div_eq_one_iff_eq (mul_ne_zero hPiC (mul_ne_zero hψd hDC))).mpr
    calc
      _ = C * ((τ : ℂ) * (Real.sqrt (2 * Real.pi / v) : ℂ)) := by ring
      _ = C * (((2 * Real.pi : ℝ) : ℂ) * (D : ℂ)) := by rw [hNormalized]
      _ = _ := by ring
  refine ⟨q, a, B, β, v, R, A, K, hq, ha, hβ, hv, hB, hAmp, hDom, hR, hR0,
    hExp, hA, fun _ => rfl, ?_, ?_⟩
  · rw [ha0]
    exact hLimit
  intro n
  let F : ℂ → ℂ := fun w => deriv ψ w * φ w ^ n.succ
  have hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 τ) := by
    intro w hw
    have hw' : w ∈ Metric.ball 0 r := by
      refine Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hτr)
    exact (hψAnalytic w).deriv.mul ((hφ w hw').pow _)
  have hLag : (n.succ : ℂ) * WP.coeff (ψ ∘ Y) n.succ = WP.coeff F n :=
    lagrange_burmann_coeff_succ (hφ _ h0mem) hφ0 hY hY0 hYEq (hψAnalytic 0) n
  let J : ℂ := ∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ
  have hFourier : ((b : ℂ) ^ n.succ)⁻¹ * (τ : ℂ) ^ n * WP.coeff F n =
      (((2 * Real.pi : ℝ) : ℂ))⁻¹ * J := by
    rw [coefficient_centered_circle_identity F τ ((b : ℂ) ^ n.succ)⁻¹ n hτ hF]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    have he : Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) = (z t ^ n)⁻¹ := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      ring
    change Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) * ((b : ℂ) ^ n.succ)⁻¹ *
      F ((τ : ℂ) * z t) = a t * q t ^ n.succ
    rw [he]
    dsimp only [a, q, F]
    rw [div_pow, mul_pow, pow_succ (z t)]
    field_simp [hbC, Complex.exp_ne_zero, z]
  let s := Real.sqrt (n.succ : ℝ)
  have hn : (n.succ : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [s]; positivity)
  have hPower : (((n.succ : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) =
      ((n.succ : ℂ) * (s : ℂ))⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (mul_ne_zero hn hsc)).2
    exact_mod_cast negative_three_halves_mul (x := (n.succ : ℝ)) (by positivity)
  have hCoefScaled : ((τ / b : ℝ) : ℂ) ^ n.succ * WP.coeff (ψ ∘ Y) n.succ *
      (n.succ : ℂ) = (τ : ℂ) * ((((2 * Real.pi : ℝ) : ℂ))⁻¹ * J) := by
    rw [← hFourier, ← hLag, Complex.ofReal_div, div_pow, pow_succ (τ : ℂ), div_eq_mul_inv]
    ring
  change K * ((s : ℂ) * J) = ratio n.succ
  dsimp only [ratio]
  rw [hPower]
  symm
  calc
    _ = (((τ / b : ℝ) : ℂ) ^ n.succ * WP.coeff (ψ ∘ Y) n.succ * (n.succ : ℂ)) *
        (s : ℂ) / (C * (D : ℂ)) := by
          field_simp [hn, hsc, hψd, hDC]
    _ = _ := by
      rw [hCoefScaled]
      dsimp only [K]
      ring

/-- The exact inverse-composition asymptotic follows by coefficient extraction
from the original analytic germ and saddle analysis on the critical circle. -/
theorem ordinary_singular_inverse_composition :
    OrdinarySingularInverseCompositionTarget := by
  intro φ Y r τ hτ hτr hφ hCoeffs h0 h1 _h2 hCritical hb hd hY hY0 hYEq ψ hψ hψd
  obtain ⟨q, a, B, β, v, R, A, K, hq, ha, hβ, hv, hB, hAmp, hDom,
    hR, hR0, hExp, _, _, hLimit, hRatio⟩ :=
    inverse_composition_saddle hτ hτr hφ hCoeffs h0 h1 hCritical hb hd hY hY0 hYEq hψ hψd
  have hRc : ContinuousAt (fun t : ℝ => R (t : ℂ)) 0 := by
    have hu : ContinuousAt R ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero] using hR.continuousAt
    exact hu.comp Complex.continuous_ofReal.continuousAt
  have hRz : R ((0 : ℝ) : ℂ) = -(v : ℂ) / 2 := by
    simpa only [Complex.ofReal_zero] using hR0
  have hSaddle := gaussian_saddle_integral hq ha hβ hv hB hAmp hDom _ hRc hRz hExp
  have hScaled := (tendsto_const_nhds (x := K)).mul hSaddle
  rw [hLimit] at hScaled
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact hScaled.congr' (Eventually.of_forall hRatio)

end Classical
end WP.V5.Brownian.BC.CoefficientRoot

end
