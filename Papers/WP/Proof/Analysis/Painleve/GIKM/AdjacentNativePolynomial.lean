import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentNativeCoordinates

/-! Fixed N=1 normalization of the same original family, with its genuine
native error and original real-power decay. -/
noncomputable section
namespace WP.Analysis.PainleveAdjacentActual
open Complex PainleveNativeActual PainleveGIKMActual
open WP.External.PainleveAnalytic hiding action
open WP.HigherOrder

lemma native_polar_comp (b θ q p : ℝ) (hb : 0 < b) :
    polarPower (Real.rpow b q) (q * θ) p = polarPower b θ (q * p) := by
  unfold polarPower
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul hb.le]
  congr 1
  congr 1
  push_cast
  ring

lemma native_polar_inv (b θ p : ℝ) (hb : 0 < b) :
    (polarPower b θ p)⁻¹ = polarPower b θ (-p) := by
  unfold polarPower
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_neg hb.le, mul_inv_rev, Complex.ofReal_inv]
  have he : Complex.I * (((-p) * θ : ℝ) : ℂ) = -(Complex.I * ((p * θ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [he, Complex.exp_neg]
  ring

lemma native_polar_norm (b θ p : ℝ) (hb : 0 < b) :
    ‖polarPower b θ p‖ = Real.rpow b p := by
  exact polarPower_norm b θ p hb

def nativeFirstPolynomial (x : ℂ) : ℂ :=
  fifthRoot x ^ 2 - 1 / (48 * fifthRoot x ^ 8)

/-- The original a0=1,a1=-1/48 polynomial, on the principal native branch. -/
lemma original_polynomial_one_native (t θ : ℝ) (ht : 0 < t)
    (hθl : -Real.pi < θ) (hθu : θ ≤ Real.pi) :
    algebraicPolynomial zeroInstantonCoefficient 1
      (Real.rpow (t / action) (4 / 5)) (4 * θ / 5) =
        nativeFirstPolynomial (ray θ t) := by
  have hb : 0 < t / action := div_pos ht action_pos
  have hlead : polarPower (Real.rpow (t / action) (4 / 5)) (4 * θ / 5) (1 / 2) =
      fifthRoot (ray θ t) ^ 2 := by
    have hc := native_polar_comp (t / action) θ (4 / 5) (1 / 2) hb
    have hq := fifthRoot_ray_pow t θ ht hθl hθu 2
    norm_num at hc hq
    simpa only [Real.rpow_eq_pow, show 4 * θ / 5 = (4 / 5 : ℝ) * θ by ring]
      using hc.trans hq.symm
  have htail : polarPower (Real.rpow (t / action) (4 / 5)) (4 * θ / 5) (-2) =
      (fifthRoot (ray θ t) ^ 8)⁻¹ := by
    have hc := native_polar_comp (t / action) θ (4 / 5) (-2) hb
    have hq := fifthRoot_ray_pow t θ ht hθl hθu 8
    have hi := native_polar_inv (t / action) θ (8 / 5) hb
    norm_num at hc hq hi
    rw [← hq] at hi
    simpa only [Real.rpow_eq_pow, show 4 * θ / 5 = (4 / 5 : ℝ) * θ by ring]
      using hc.trans hi.symm
  norm_num [algebraicPolynomial, Finset.sum_range_succ]
  simp only [Real.rpow_eq_pow] at hlead htail
  rw [hlead, htail]
  unfold nativeFirstPolynomial
  ring

lemma nativeTransform_eq_original_error (k : ℤ) (x : ℂ) (hx : x ≠ 0) :
    nativeTransform (family k) x =
      (family k (coordinate x) - nativeFirstPolynomial x) / fifthRoot x ^ 2 := by
  have hq := fifthRoot_ne_zero x
  have hc : 1 / (48 * fifthRoot x ^ 10) = 4 / (25 * x ^ 2) := by
    rw [fifthRoot_pow_ten x hx]
    field_simp [hx]
    ring
  unfold nativeTransform nativeFirstPolynomial coordinate
  rw [← hc]
  field_simp [hq]
  ring

lemma native_decay_power_identity (t : ℝ) (ht : 0 < t) :
    Real.rpow (Real.rpow (t / action) (4 / 5)) (-9 / 2) /
      Real.rpow (t / action) (2 / 5) = action ^ 4 * Real.rpow t (-4) := by
  have hb : 0 < t / action := div_pos ht action_pos
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul hb.le, ← Real.rpow_sub hb]
  have he : (4 / 5 : ℝ) * (-9 / 2) - 2 / 5 = -4 := by ring
  rw [he]
  have hbn : (t / action) ^ (-4 : ℝ) = ((t / action) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hb.le]
    norm_num
  have htn : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg ht.le]
    norm_num
  rw [hbn, htn, div_pow, inv_div]
  ring

end WP.Analysis.PainleveAdjacentActual
