import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSteepestMonotonicity

/-! The original steepest arms approach the endpoints from inside the principal spectral cone. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex

private lemma saddle_angle_square_bound (q : ℝ) :
    144 * saddleP q ^ 2 * q ^ 2 < (5 + 2 * Real.sqrt 5) * (3 * saddleD q - 1) ^ 2 := by
  let t := q ^ 2
  let s := Real.sqrt 5
  let d := saddleD q
  let A := 50 + 20 * s + (48 + 48 * s) * t + (288 / 5 : ℝ) * s * t ^ 2
  let B := 30 + 12 * s + 72 * t
  have ht : 0 ≤ t := sq_nonneg q
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hd : 0 ≤ d := (zero_le_one.trans (saddleD_ge_one q))
  have hd2 : d ^ 2 = 1 + (8 / 3 : ℝ) * t + (16 / 5 : ℝ) * t ^ 2 := by
    change saddleD q ^ 2 = 1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * (q ^ 2) ^ 2
    rw [saddleD_sq]
    ring
  have hP : saddleP q ^ 2 = t + 1 / 2 + d / 2 := saddleP_sq q
  have hSquare : A ^ 2 - (B * d) ^ 2 =
        2880 + 1280 * s + (5760 + 3072 * s) * t + (3456 + 3456 * s) * t ^ 2 := by
    rw [mul_pow, hd2]
    dsimp only [A, B]
    ring_nf
    rw [hs2]
    ring
  have hBt : 0 ≤ B * d := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hDiff : 0 < A - B * d := by
    by_contra! h
    have hle := pow_le_pow_left₀ hA.le (sub_nonpos.mp h) 2
    have hPos : 0 < A ^ 2 - (B * d) ^ 2 := by rw [hSquare]; positivity
    linarith
  change 144 * saddleP q ^ 2 * t < (5 + 2 * s) * (3 * d - 1) ^ 2
  rw [← sub_pos]
  have hEq : (5 + 2 * s) * (3 * d - 1) ^ 2 - 144 * saddleP q ^ 2 * t = A - B * d := by
    dsimp only [A, B]
    rw [hP]
    linear_combination (45 + 18 * s) * hd2
  rwa [hEq]

private lemma saddle_cos_endpoint_sq :
    (Real.cos (2 * Real.pi / 5)) ^ 2 * (6 + 2 * Real.sqrt 5) = 1 := by
  let s := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hCos : Real.cos (2 * Real.pi / 5) = (s - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
      Real.cos_two_mul, Real.cos_pi_div_five]
    change 2 * ((1 + s) / 4) ^ 2 - 1 = (s - 1) / 4
    linear_combination hs2 / 8
  rw [hCos]
  change ((s - 1) / 4) ^ 2 * (6 + 2 * s) = 1
  linear_combination (s + 1) * hs2 / 8

/-- Each finite point of the original steepest contour is inside the original spectral cone. -/
theorem saddleContour_abs_arg_lt_cone_end {a : ℝ} (ha : 0 < a) (q : ℝ) :
    |(saddleContour a q).arg| < 2 * Real.pi / 5 := by
  let z := saddleContour a q
  have hzRe : 0 < z.re := ha.trans_le (saddleContour_re_lower ha q)
  have hz : z ≠ 0 := fun h => hzRe.ne' (h ▸ zero_re)
  let R := 5 + 2 * Real.sqrt 5
  have hPart : z.im ^ 2 < R * z.re ^ 2 := by
    have h := mul_lt_mul_of_pos_left (saddle_angle_square_bound q) (sq_pos_of_pos ha)
    change (saddleContour a q).im ^ 2 < R * (saddleContour a q).re ^ 2
    rw [saddleContour_im, saddleContour_re]
    dsimp only [R]
    linarith only [show (-6 * a * saddleP q * q) ^ 2 =
        a ^ 2 * (144 * saddleP q ^ 2 * q ^ 2) / 4 by ring,
      show (5 + 2 * Real.sqrt 5) * (a * (-(1 / 2 : ℝ) + (3 / 2 : ℝ) * saddleD q)) ^ 2 =
        a ^ 2 * ((5 + 2 * Real.sqrt 5) * (3 * saddleD q - 1) ^ 2) / 4 by ring,
      h]
  have hNorm : ‖z‖ ^ 2 < (6 + 2 * Real.sqrt 5) * z.re ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    dsimp only [R] at hPart
    linarith only [hPart,
      show z.re * z.re + z.im * z.im - (6 + 2 * Real.sqrt 5) * z.re ^ 2 =
        z.im ^ 2 - (5 + 2 * Real.sqrt 5) * z.re ^ 2 by ring]
  have hBeta : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hCosSq : (Real.cos (2 * Real.pi / 5)) ^ 2 < (Real.cos z.arg) ^ 2 := by
    rw [cos_arg hz, div_pow]
    apply (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mpr
    have h := mul_lt_mul_of_pos_left hNorm (sq_pos_of_pos hBeta)
    rwa [← mul_assoc, saddle_cos_endpoint_sq, one_mul] at h
  have hCos : Real.cos (2 * Real.pi / 5) < Real.cos z.arg := by
    by_contra! h
    have hZCos : 0 ≤ Real.cos z.arg := by rw [cos_arg hz]; positivity
    exact hCosSq.not_ge (pow_le_pow_left₀ hZCos h 2)
  by_contra! h
  have hOrder := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * Real.pi / 5 by positivity [Real.pi_pos]) (abs_arg_le_pi z) h
  exact hCos.not_ge (by simpa only [Real.cos_abs] using hOrder)

end WP.Analysis.PainleveKapaevSaddleActual
