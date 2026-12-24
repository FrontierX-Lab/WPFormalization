import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryCoordinate

/-! The phase on the angular region between an Airy preimage and its straight physical ray. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex

/-- The Airy angle stays on the physical side of the real axis and moves towards it. -/
theorem kapaevAiryCoordinate_arg_same_half {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a) :
    let θ := arg (kapaevAiryCoordinate a u)
    (0 < u.im → 0 < θ ∧ θ ≤ arg u) ∧ (u.im < 0 → arg u ≤ θ ∧ θ < 0) := by
  intro θ
  let w := 1 - u / (5 * (a : ℂ))
  obtain ⟨hArg, hQuarter, hOpp⟩ := kapaevAiryCoordinate_arg_shift ha hu hNorm
  change θ = arg u + (2 / 3 : ℝ) * arg w at hArg
  change |arg w| < Real.pi / 4 at hQuarter
  change (0 ≤ arg u ∧ arg w ≤ 0) ∨ (arg u ≤ 0 ∧ 0 ≤ arg w) at hOpp
  have h5 : 0 < 5 * a := by positivity
  have hDen : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
  have hDiv : u / (5 * (a : ℂ)) = u * (((5 * a)⁻¹ : ℝ) : ℂ) := by
    rw [hDen, div_eq_mul_inv, ofReal_inv]
  have hwRe : w.re = 1 - u.re / (5 * a) := by
    dsimp only [w]
    rw [hDiv, sub_re, one_re, re_mul_ofReal, div_eq_mul_inv]
  have hwIm : w.im = -(u.im / (5 * a)) := by
    dsimp only [w]
    rw [hDiv, sub_im, one_im, im_mul_ofReal, div_eq_mul_inv, zero_sub]
  have hScale : u.re / (5 * a) ≤ 1 / 5 := (div_le_iff₀ h5).mpr (by
    have h := (re_le_norm u).trans hNorm
    linarith only [h])
  have hw : w ≠ 0 := by
    intro hz
    rw [hz, zero_re] at hwRe
    linarith only [hwRe, hScale]
  have hUArg : |arg u| < Real.pi :=
    abs_lt.mpr ⟨neg_pi_lt_arg u, arg_lt_pi_iff.mpr (hu.imp le_of_lt id)⟩
  have hSum : |arg u + arg w| < Real.pi := by
    obtain ⟨hul, huh⟩ := abs_lt.mp hUArg
    obtain ⟨hwl, hwh⟩ := abs_lt.mp hQuarter
    rcases hOpp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    all_goals exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hProdArg := Complex.arg_mul (slitPlane_ne_zero hu) hw
    ⟨(abs_lt.mp hSum).1, (abs_lt.mp hSum).2.le⟩
  have hProdIm : (u * w).im = u.im * (1 - 2 * (u.re / (5 * a))) := by
    rw [Complex.mul_im, hwRe, hwIm]
    ring
  have hP : 0 < 1 - 2 * (u.re / (5 * a)) := by linarith only [hScale]
  have arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg z := by
    have hn := arg_nonneg_iff.mpr hz.le
    rcases lt_or_eq_of_le hn with h | h
    · exact h
    · exact (hz.ne' (arg_eq_zero_iff.mp h.symm).2).elim
  constructor
  · intro hi
    have hup := arg_pos_of_im_pos hi
    have hwp : arg w ≤ 0 := (hOpp.resolve_right fun hBad => hup.not_ge hBad.1).2
    have hp : 0 < arg (u * w) := arg_pos_of_im_pos (by rw [hProdIm]; exact mul_pos hi hP)
    exact ⟨by linarith only [hArg, hProdArg, hup, hp],
      by linarith only [hArg, hwp]⟩
  · intro hi
    have hun := arg_neg_iff.mpr hi
    have hwn : 0 ≤ arg w := (hOpp.resolve_left fun hBad => hun.not_ge hBad.1).2
    have hn : arg (u * w) < 0 := arg_neg_iff.mpr (by
      rw [hProdIm]
      exact mul_neg_of_neg_of_pos hi hP)
    exact ⟨by linarith only [hArg, hwn],
      by linarith only [hArg, hProdArg, hun, hn]⟩

/-- The angular region where the left sector changes lies in the decaying half of the Airy phase. -/
theorem kapaevAiryCoordinate_arg_ge_half_pi_of_left {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a)
    (hU : 2 * Real.pi / 3 ≤ |arg u|) :
    Real.pi / 2 < |arg (kapaevAiryCoordinate a u)| := by
  let w := 1 - u / (5 * (a : ℂ))
  obtain ⟨hArg, hQuarter, _⟩ := kapaevAiryCoordinate_arg_shift ha hu hNorm
  change arg (kapaevAiryCoordinate a u) = arg u + (2 / 3 : ℝ) * arg w at hArg
  change |arg w| < Real.pi / 4 at hQuarter
  have hTri := abs_add_le (arg (kapaevAiryCoordinate a u)) (-((2 / 3 : ℝ) * arg w))
  rw [hArg, add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ))]
    at hTri
  rw [← hArg] at hTri
  linarith only [hTri, hQuarter, hU]

private lemma cpow_three_halves_re {z : ℂ} (hz : z ≠ 0) :
    (z ^ (3 / 2 : ℂ)).re = ‖z‖ ^ (3 / 2 : ℝ) * Real.cos ((3 / 2 : ℝ) * arg z) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im]
  ring_nf

/-- The phase controls exponential decay between a curved left Airy ray and its straight ray. -/
theorem kapaevG_re_ge_on_left_airy_alignment {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a)
    (hU : 2 * Real.pi / 3 ≤ |arg u|)
    (hZ : |arg (kapaevAiryCoordinate a u)| ≤ 2 * Real.pi / 3) :
    ‖kapaevAiryCoordinate a u‖ ^ (3 / 2 : ℝ) / 3 ≤
      (kapaevG a (u - 2 * (a : ℂ))).re := by
  let z := kapaevAiryCoordinate a u
  have hLow : Real.pi / 2 < |arg z| := kapaevAiryCoordinate_arg_ge_half_pi_of_left ha hu hNorm hU
  have hz : z ≠ 0 := by
    intro h
    rw [h, Complex.arg_zero, abs_zero] at hLow
    linarith only [hLow, Real.pi_pos]
  have hCos₀ : Real.cos ((3 / 2 : ℝ) * |arg z|) ≤ Real.cos (3 * Real.pi / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [hZ])
      (by linarith only [hLow])
  have hCos₁ : Real.cos (3 * Real.pi / 4) ≤ -(1 / 2 : ℝ) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hS := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 by norm_num)
    linarith only [hS]
  have hCos : Real.cos ((3 / 2 : ℝ) * arg z) ≤ -(1 / 2 : ℝ) := by
    have hEq : |(3 / 2 : ℝ) * arg z| = (3 / 2 : ℝ) * |arg z| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ))]
    rw [← Real.cos_abs ((3 / 2 : ℝ) * arg z), hEq]
    exact hCos₀.trans hCos₁
  have hPhase := (kapaevAiryGaugeAndPhase_of_slit ha hu (by linarith only [hNorm, ha])).2
  change kapaevG a (u - 2 * (a : ℂ)) = -ActualAiry.airySaddlePhase z at hPhase
  rw [hPhase, ActualAiry.airySaddlePhase, neg_re, Complex.mul_re]
  norm_num [cpow_three_halves_re hz]
  have hBound := mul_le_mul_of_nonneg_left hCos
    (Real.rpow_nonneg (norm_nonneg z) (3 / 2 : ℝ))
  linarith only [hBound]

end WP.Analysis.PainleveKapaevSaddleActual
