import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactSpectralModes
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleInsideSpectralCone

/-! A radial continuation inside the original recessive spectral cone has a decreasing phase. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set PainleveInfinityActual PainleveSpectralConeActual PainlevePhaseInverseActual

private lemma coneRootUnit_re_ge_half {φ : ℝ} (hφ : |φ| < 2 * Real.pi / 5) :
    (coneRootUnit φ).re ≥ 1 / 2 := by
  rw [coneRootUnit, Complex.exp_re]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
    one_mul, sub_zero, zero_add, Real.exp_zero]
  rw [← Real.cos_pi_div_three, ← Real.cos_abs (φ / 2)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.pi_pos])

private lemma branchRoot_spectralRay {r φ : ℝ} (hr : 0 < r)
    (hφ : |φ| < 2 * Real.pi / 5) :
    branchRoot (spectralConeRay r φ) = (Real.sqrt r : ℂ) * coneRootUnit φ := by
  have hSq : spectralConeRay r φ = ((Real.sqrt r : ℂ) * coneRootUnit φ) ^ 2 := by
    rw [spectralConeRay_square, Real.sq_sqrt hr.le]
  rw [hSq, branchRoot_square_of_re_pos]
  have hp := coneRootUnit_re_ge_half hφ
  have hsr := Real.sqrt_pos.mpr hr
  rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  positivity

private lemma branchRoot_re_nonneg (z : ℂ) : 0 ≤ (branchRoot z).re := by
  have hCast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [branchRoot, ← hCast, Complex.cpow_ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc ?_)
  exact ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩

private lemma branchRoot_shift_spectralRay_le {a r φ : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hφ : |φ| < 2 * Real.pi / 5) :
    ‖branchRoot (spectralConeRay r φ + 2 * a) - branchRoot (spectralConeRay r φ)‖ ≤
      4 * a / Real.sqrt r := by
  let z := spectralConeRay r φ
  let t := Real.sqrt r
  let u := branchRoot (z + 2 * a)
  let v := branchRoot z
  have ht : 0 < t := Real.sqrt_pos.mpr hr
  have hV : t / 2 ≤ v.re := by
    change t / 2 ≤ (branchRoot (spectralConeRay r φ)).re
    rw [branchRoot_spectralRay hr hφ, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have h := mul_le_mul_of_nonneg_left (coneRootUnit_re_ge_half hφ) ht.le
    simpa only [mul_one_div, mul_one] using h
  have hU := branchRoot_re_nonneg (z + 2 * a)
  have hLower : t / 2 ≤ ‖u + v‖ := by
    have h := re_le_norm (u + v)
    rw [add_re] at h
    linarith only [show 0 ≤ u.re from hU, hV, h]
  have hF : (u - v) * (u + v) = (2 * a : ℂ) := by
    change (branchRoot (z + 2 * a) - branchRoot z) *
      (branchRoot (z + 2 * a) + branchRoot z) = _
    rw [mul_comm, ← sq_sub_sq, branchRoot_sq, branchRoot_sq, add_sub_cancel_left]
  have hNorm := congrArg norm hF
  rw [norm_mul, norm_mul, Complex.norm_two, norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at hNorm
  change ‖u - v‖ ≤ 4 * a / t
  apply (le_div_iff₀ ht).mpr
  have h := mul_le_mul_of_nonneg_left hLower (norm_nonneg (u - v))
  linarith only [hNorm, h,
    show ‖u - v‖ * (t / 2) = ‖u - v‖ * t / 2 by ring]

/-- Beyond 24 times the scale, each interior ray near a saddle direction has a decreasing phase. -/
theorem kapaevG_radial_derivative_re_le {a r φ : ℝ} (ha : 0 < a) (hr : 24 * a ≤ r)
    (hφ : |φ| < 2 * Real.pi / 5) (hc : Real.cos (5 * φ / 2) ≤ -(1 / 2)) :
    (deriv (fun s : ℝ => kapaevG a (spectralConeRay s φ)) r).re ≤
      -(r * Real.sqrt r) / 2 := by
  let u := coneRootUnit φ
  let z := spectralConeRay r φ
  let t := Real.sqrt r
  have hr₀ : 0 < r := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr hr₀
  have ht2 : t ^ 2 = r := Real.sq_sqrt hr₀.le
  have hu2 : u ^ 2 = exp (I * (φ : ℂ)) := coneRootUnit_square _
  have hN : ‖u ^ 2‖ = 1 := by rw [norm_pow, coneRootUnit_norm, one_pow]
  have hz : z = (r : ℂ) * u ^ 2 := by rw [hu2]; rfl
  have hzr : ‖z‖ = r := spectralConeRay_norm hr₀.le _
  have hBranch : z + 2 * a ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    have hr' : 0 < Real.cos φ := by
      apply Real.cos_pos_of_mem_Ioo
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hφ
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    change 0 < (spectralConeRay r φ + 2 * (a : ℂ)).re
    simp [spectralConeRay, Complex.exp_re, Complex.mul_re]
    linarith [mul_pos hr₀ hr']
  have hLine : HasDerivAt (fun s : ℝ => spectralConeRay s φ) (u ^ 2) r := by
    rw [hu2]
    exact Complex.ofRealCLM.hasDerivAt.mul_const _ |>.congr_deriv (one_mul _)
  have hD := (kapaevG_hasDerivAt_saddle a hBranch).scomp r hLine
  change (deriv (kapaevG a ∘ fun s : ℝ => spectralConeRay s φ) r).re ≤ _
  rw [hD.deriv, smul_eq_mul, mul_comm]
  let w := branchRoot (z + 2 * a)
  let v := branchRoot z
  have hv : v = (t : ℂ) * u := branchRoot_spectralRay hr₀ hφ
  have hW : ‖w‖ ≤ 2 * t := by
    have h := congrArg norm (branchRoot_sq (z + 2 * a))
    rw [norm_pow] at h
    have hLower := norm_add_le z (2 * (a : ℂ))
    rw [hzr, norm_mul, Complex.norm_two, norm_real, Real.norm_eq_abs, abs_of_pos ha] at hLower
    have hSq : ‖w‖ ^ 2 ≤ (2 * t) ^ 2 := by
      change ‖branchRoot (z + 2 * a)‖ ^ 2 ≤ _
      rw [h]
      nlinarith only [hLower, hr, ht2, ha]
    by_contra! hNot
    exact hSq.not_gt (pow_lt_pow_left₀ hNot (by positivity) (by decide))
  have hDelta : ‖(z - a) * w - z * v‖ ≤ 6 * a * t := by
    rw [show (z - a) * w - z * v = z * (w - v) - (a : ℂ) * w by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hzr, norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hShift : ‖w - v‖ ≤ 4 * a / t := branchRoot_shift_spectralRay_le ha.le hr₀ hφ
    calc
      _ ≤ r * (4 * a / t) + a * (2 * t) := by gcongr
      _ = _ := by rw [← ht2]; field_simp [ht.ne']; ring
  have hLead : (2 * (z * v) * u ^ 2).re = 2 * (r * t) * Real.cos (5 * φ / 2) := by
    rw [hz, hv, show (2 : ℂ) * ((r : ℂ) * u ^ 2 * ((t : ℂ) * u)) * u ^ 2 =
        ((2 * (r * t) : ℝ) : ℂ) * u ^ 5 by push_cast; ring, coneRootUnit_fifth]
    simp [Complex.mul_re, Complex.exp_re]
  have hErr : ‖2 * ((z - a) * w - z * v) * u ^ 2‖ ≤ 12 * a * t := by
    rw [norm_mul, norm_mul, Complex.norm_two, hN, mul_one]
    linarith only [hDelta]
  have hSplit : 2 * (z - a) * w * u ^ 2 =
      2 * (z * v) * u ^ 2 + 2 * ((z - a) * w - z * v) * u ^ 2 := by ring
  change (2 * (z - a) * w * u ^ 2).re ≤ _
  rw [hSplit, add_re, hLead]
  have hA := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * (r * t) by positivity)
  have hB := (re_le_norm (2 * ((z - a) * w - z * v) * u ^ 2)).trans hErr
  have hC := mul_le_mul_of_nonneg_right hr ht.le
  linarith only [hA, hB, hC]

end WP.Analysis.PainleveKapaevSaddleActual
